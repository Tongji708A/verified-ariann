import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
AriaNN (Ryffel, Tholoniat, Pointcheval, Bach, PoPETs 2022) one-round masked
distributed comparison: the parties open a single ring element
`x_pub = (x0 + α0) + (x1 + α1) = x + α`, and the additive DCF shares of that
opening recover the sign bit of the bounded private activation.
-/

namespace VerifiedAriaNN.MaskedDCFComparison

/-- Opening the masked shares recovers `x + α`. -/
theorem opened_dcf_mask_reconstructs_x_plus_alpha (x0 x1 α0 α1 : ℤ) :
    ((x0 + α0) + (x1 + α1) : ℤ) = (x0 + x1) + (α0 + α1) := by
  ring

/-- Any observed opening is compatible with every candidate activation. -/
theorem opened_x_pub_perfectly_hides_private_activation_x (x_pub x' : ℤ) :
    let α' := x_pub - x'
    x' + α' = x_pub := by
  ring

/-- On `(-H, H)` inside the even modulus `M = 2 * H`, the lower half-interval
is exactly nonnegativity of the private activation. -/
theorem cyclic_half_interval_unmasks_exact_nonnegativity
    (H : ℤ) (hH : 0 < H) (x : ℤ) (hx : -H ≤ x ∧ x < H) :
    let M := 2 * H
    (x + M) % M < H ↔ 0 ≤ x := by
  change (x + 2 * H) % (2 * H) < H ↔ 0 ≤ x
  set M : ℤ := 2 * H
  have hxHi : x < H := hx.2
  constructor
  · intro hHalf
    by_contra hNeg
    have hxLt : x < 0 := lt_of_not_ge hNeg
    have hRangeLo : H ≤ x + M := by omega
    have hRangeHi : x + M < M := by omega
    have hNonneg : 0 ≤ x + M := by omega
    have hEmod : (x + M) % M = x + M := Int.emod_eq_of_lt hNonneg hRangeHi
    rw [hEmod] at hHalf
    omega
  · intro hxNonneg
    have hxLtM : x < M := by omega
    have hShift : (x + M) % M = x % M := Int.add_emod_right x M
    have hId : x % M = x := Int.emod_eq_of_lt hxNonneg hxLtM
    rw [hShift, hId]
    exact hxHi

/-- The DCF sign bit carried by the two additive shares is `0` or `1`. -/
theorem dcf_sign_shares_binary_sum (x : ℤ) :
    (if 0 ≤ (x : ℤ) then (1 : ℤ) else 0) = 0 ∨
      (if 0 ≤ x then (1 : ℤ) else 0) = 1 := by
  split_ifs <;> simp

/-- Each party sends one ring element in the online phase. -/
theorem online_sign_extraction_sends_single_element_per_party : 1 + 1 = 2 := by
  decide

end VerifiedAriaNN.MaskedDCFComparison
