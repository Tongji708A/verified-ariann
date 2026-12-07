import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
AriaNN (Ryffel, Tholoniat, Pointcheval, Bach, PoPETs 2022) multiplies
matrices with one structured Beaver triple: the parties open
`E = X - A` (`m × k`) and `D = W - B` (`k × n`) once, then finish the
product locally. A naive scalar Beaver triple opens two field elements
for every one of the `m * k * n` scalar multiplications.
-/

namespace VerifiedAriaNN.MatrixBeaverAmortization

/-- Online matrix elements opened by one structured Beaver triple. -/
def matrixBeaverOnlineElems (m k n : ℕ) : ℕ :=
  2 * (m * k + k * n)

/-- Online field elements opened by `m * k * n` independent scalar Beaver triples
(two openings per product, counted on both parties). -/
def scalarBeaverOnlineElems (m k n : ℕ) : ℕ :=
  4 * m * k * n

/-- Reconstructing `X * W` from additive shares of a matrix Beaver triple.
`[CommRing R]` covers scalar blocks and any commutative coefficient ring. -/
theorem matrix_beaver_algebraic_identity {R : Type} [CommRing R]
    (C0 C1 A B E X D W A0 A1 B0 B1 : R)
    (hC : C0 + C1 = A * B) (hE : E = X - A) (hD : D = W - B)
    (hA : A0 + A1 = A) (hB : B0 + B1 = B) :
    (C0 + E * B0 + A0 * D + E * D) + (C1 + E * B1 + A1 * D) = X * W := by
  have hsum : (C0 + E * B0 + A0 * D + E * D) + (C1 + E * B1 + A1 * D) =
      (C0 + C1) + E * (B0 + B1) + (A0 + A1) * D + E * D := by ring
  rw [hsum, hC, hA, hB, hE, hD]
  ring

/-- For every non-trivial matmul shape the matrix opening is strictly smaller. -/
theorem matrix_beaver_strictly_beats_scalar_beaver (m k n : ℕ)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    matrixBeaverOnlineElems m k n < scalarBeaverOnlineElems m k n := by
  unfold matrixBeaverOnlineElems scalarBeaverOnlineElems
  have h1 : m + n ≤ m * n := by nlinarith
  nlinarith

/-- A 128×512 by 512×10 fully connected layer sends more than 18× fewer online elements. -/
theorem concrete_128x512_by_512x10_fc_layer_saving :
    matrixBeaverOnlineElems 128 512 10 * 18 < scalarBeaverOnlineElems 128 512 10 := by
  unfold matrixBeaverOnlineElems scalarBeaverOnlineElems
  decide

/-- A 256×256 square product cuts online communication by exactly 256×. -/
theorem concrete_256x256_square_matmul_256x_saving :
    matrixBeaverOnlineElems 256 256 256 * 256 = scalarBeaverOnlineElems 256 256 256 := by
  unfold matrixBeaverOnlineElems scalarBeaverOnlineElems
  decide

/-- A batch of size `B` reopens the activation mask per row and reuses the opened weight difference `D`. -/
theorem batch_size_B_reuses_opened_weight_diff_D (B k d out : ℕ)
    (hB : 2 ≤ B) (hout : 1 ≤ d * out) :
    B * (k * d) + d * out < B * (k * d + d * out) := by
  nlinarith

end VerifiedAriaNN.MatrixBeaverAmortization
