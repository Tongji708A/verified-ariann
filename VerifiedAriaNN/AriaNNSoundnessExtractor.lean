import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
AriaNN masks each activation in a modular ring before a distributed
comparison. A single threshold `x_pub ≥ α` mis-classifies values that
wrapped past the modulus. The corrected test recenters by `α` and
compares against the half-ring width.
-/

namespace VerifiedAriaNN.AriaNNSoundnessExtractor

/-- In the 4-bit ring `M = 16`, activation `x = 3` is nonnegative, but the
masked public value `(3 + 14) % 16 = 1` falls below the mask `α = 14`.
A naive test `x_pub ≥ α` therefore reports the opposite sign. -/
theorem naive_single_threshold_dcf_flips_sign_on_modular_wrap :
    (0 ≤ (3 : ℤ)) ∧ decide ((3 + 14) % 16 < (14 : ℤ)) = true := by
  decide

/-- Recentering the same public value, `((1 - 14) % 16) = 3`, lands strictly
below the half-ring width `H = 8`, recovering the true nonnegative sign. -/
theorem ariann_cyclic_subtracted_interval_correctly_classifies_wrapped_x :
    (((1 : ℤ) - 14) % 16 = 3) ∧ decide ((3 : ℤ) < 8) = true := by
  decide

/-- Adding the same mask to two neurons cancels, so the difference of the
masked activations is the difference of the private activations. -/
theorem reusing_dcf_key_across_two_neurons_leaks_activation_difference
    (x1 x2 α : ℤ) : (x1 + α) - (x2 + α) = x1 - x2 := by
  ring

/-- A negative activation `x = -3` with the same mask recenters to `13`,
which sits in the upper half-ring and is correctly rejected by `< 8`. -/
theorem negative_input_correctly_lands_in_upper_half_ring :
    ((((-3 : ℤ) + 14) % 16 - 14) % 16 = 13) ∧ ¬ ((13 : ℤ) < 8) := by
  decide

end VerifiedAriaNN.AriaNNSoundnessExtractor
