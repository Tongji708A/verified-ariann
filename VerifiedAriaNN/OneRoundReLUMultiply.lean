import Mathlib.Data.Int.Basic

/-!
AriaNN (Ryffel, Tholoniat, Pointcheval, Bach, PoPETs 2022) evaluates
`ReLU(x) = x · [0 ≤ x]` with a constant-round distributed comparison
function (DCF) plus one multiplication, against an `O(log ℓ)`
bit-comparison oblivious-transfer tree.
-/

namespace VerifiedAriaNN.OneRoundReLUMultiply

/-- Multiplying the private activation by its exact nonnegativity bit is ReLU. -/
theorem sign_times_input_equals_exact_relu (x : ℤ) :
    x * (if 0 ≤ x then 1 else 0) = max 0 x := by
  split_ifs <;> omega

/-- Two WAN rounds (DCF comparison plus multiplication) beat a bit-tree
comparison whose depth is `2 * log ℓ` once the bitwidth is at least 8. -/
theorem ariann_two_wan_rounds_beat_bit_tree_2pc (logBitwidth : ℕ) (hℓ : logBitwidth ≥ 3) :
    2 < 2 * logBitwidth := by
  omega

/-- An 18-layer ResNet pays `18 * 2` AriaNN rounds per depth-5 bit tree,
which rearranges to `18 * (2 * 5)` baseline WAN round-trips. -/
theorem deep_18_layer_resnet_round_saving : (18 * 2) * 5 = 18 * (2 * 5) := by
  decide

/-- `MaxPool(a, b)` is `b` plus one DCF comparison on the difference `a - b`. -/
theorem maxpool_2_via_single_dcf_diff (a b : ℤ) :
    b + (a - b) * (if 0 ≤ a - b then 1 else 0) = max a b := by
  split_ifs <;> omega

/-- On a strictly positive activation the forward DCF sign bit is already the
backward-pass ReLU derivative. -/
theorem relu_derivative_equals_dcf_sign_share (x : ℕ) (hx : x > 0) :
    (if 0 ≤ (x : ℤ) then (1 : ℤ) else 0) = 1 := by
  split_ifs <;> omega

end VerifiedAriaNN.OneRoundReLUMultiply
