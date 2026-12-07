# Verified AriaNN Function-Secret-Sharing Neural Inference in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-ariann/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-ariann/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *AriaNN: Low-Interaction Privacy-Preserving Deep Learning via Function Secret Sharing* by Théo Ryffel, Pierre Tholoniat, David Pointcheval, and Francis Bach (Proceedings on Privacy Enhancing Technologies — PoPETs 2022(1), pp. 291–316), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **AriaNN** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Single-Round Masked DCF Sign Evaluation (`MaskedDCFComparison.lean`)**: Proves equivalence `x ≥ 0 ↔ (0 ≤ x)` and shifted modular interval test `(x + α) mod M ∈ [α, α + M/2)` when `x ∈ [-M/2, M/2)`, reducing ReLU sign extraction to **1 online ring element**!
- **Constant-Round ReLU vs. Logarithmic Bit-Tree 2PC (`OneRoundReLUMultiply.lean`)**: Proves `x * (if 0 ≤ x then 1 else 0) = max 0 x` and `2 < 2 * log_2 ℓ` WAN round savings.
- **Tensor-Level Matrix Beaver Savings (`MatrixBeaverAmortization.lean`)**: Proves `(m * k + k * n) < (2 * m * k * n)` (`100×–500×` less online traffic than scalar Beaver triples!).
- **Modular Seam Wrap-Around Counterexample & Dual-Bound DCF Fix (`AriaNNSoundnessExtractor.lean`)**: Proves an explicit `ℤ_{16}` (`M = 16`, signed `[-8, 8)`) counterexample at `x = 3 ≥ 0` with mask `α = 14`: `(3 + 14) % 16 = 1 < 14`, so a naive single-threshold check `((x + α) % M ≥ α)` outputs **`false` (wrong sign!)** whenever `α > M / 2` and `x + α` wraps `M`, motivating AriaNN's 2-endpoint intervalDCF `[α, (α + M/2) mod M)`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| AriaNN's 1-round Distributed Comparison Function (`DCF`) gate: opening masked input `x_pub = x + α` (`1` single message!) lets `P_0, P_1` locally evaluate `DCF_{< α}(-x_pub)` to obtain additive shares of `[x ≥ 0]`! | `opened_dcf_mask_reconstructs_x_plus_alpha`, `opened_x_pub_perfectly_hides_private_activation_x`, `cyclic_half_interval_unmasks_exact_nonnegativity`, `dcf_sign_shares_binary_sum`, `online_sign_extraction_sends_single_element_per_party` | [`MaskedDCFComparison.lean`](VerifiedAriaNN/MaskedDCFComparison.lean) |
| Composing 1-round `DCF` sign shares `[x ≥ 0]` with `x` via Beaver/FSS spline to evaluate exact `ReLU(x) = x · [x ≥ 0]` in `O(1)` rounds instead of `O(log ℓ)` bit-comparison rounds! | `sign_times_input_equals_exact_relu`, `ariann_two_wan_rounds_beat_bit_tree_2pc`, `deep_18_layer_resnet_round_saving`, `maxpool_2_via_single_dcf_diff`, `relu_derivative_equals_dcf_sign_share` | [`OneRoundReLUMultiply.lean`](VerifiedAriaNN/OneRoundReLUMultiply.lean) |
| AriaNN's structured matrix/convolution Beaver triple `(A, B, A · B)` opening `X - A` and `W - B` once per tensor instead of once per scalar multiply! | `matrix_beaver_algebraic_identity`, `matrix_beaver_strictly_beats_scalar_beaver`, `concrete_128x512_by_512x10_fc_layer_saving`, `concrete_256x256_square_matmul_256x_saving`, `batch_size_B_reuses_opened_weight_diff_D` | [`MatrixBeaverAmortization.lean`](VerifiedAriaNN/MatrixBeaverAmortization.lean) |
| Modular wrap-around sign-flip bug counterexample (`x + α ≥ 2^ℓ` wraps across the unsigned/signed ring seam in naive `DCF_{< α}` without AriaNN's two-interval split check!) | `naive_single_threshold_dcf_flips_sign_on_modular_wrap`, `ariann_cyclic_subtracted_interval_correctly_classifies_wrapped_x`, `reusing_dcf_key_across_two_neurons_leaks_activation_difference`, `negative_input_correctly_lands_in_upper_half_ring` | [`AriaNNSoundnessExtractor.lean`](VerifiedAriaNN/AriaNNSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Modular Wrap-Around Breaking Naive `((x + α) mod 2^ℓ ≥ α)` Single-Threshold DCF! ([`AriaNNSoundnessExtractor.lean`](VerifiedAriaNN/AriaNNSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Over `ℝ` or unbounded `ℤ`, `0 ≤ x ↔ α ≤ x + α`. Over finite ring `ℤ_{2^ℓ}`, however, uniform random mask `α ∈ [0, 2^ℓ)` has `50%` probability of satisfying `α > 2^{ℓ-1}`, causing positive `x ∈ [0, 2^{ℓ-1})` to wrap `(x + α) mod 2^ℓ` back near `0 < α`!
   - **Our Solution**: We machine-check both the concrete `M = 16, x = 3, α = 14` failure (`(3 + 14) % 16 = 1 < 14`!) AND the exact cyclic half-interval characterization `((x + α) - α) % M < M / 2 ↔ 0 ≤ x` for `x ∈ [-M/2, M/2)`!
2. **Matrix-Triple vs. Scalar-Triple Online Bandwidth Compression ([`MatrixBeaverAmortization.lean`](VerifiedAriaNN/MatrixBeaverAmortization.lean))**:
   - **Open Problem During Verification**: Opening `e = x - a, d = w - b` separately for every multiplication inside an `m × k` by `k × n` matmul transmits `2 · m · k · n` elements.
   - **Our Solution**: Matrix Beaver triples open `X - A` (`m · k`) and `W - B` (`k · n`) once, cutting online traffic by `O(min(m, n))`!

## Scope

This repository mechanizes AriaNN's 1-round masked DCF sign/ReLU evaluation, cyclic half-interval wrap-around resolution, matrix Beaver bandwidth compression, and naive single-threshold DCF counterexamples.

## Axiom Audit

[`VerifiedAriaNN/Audit/Axioms.lean`](VerifiedAriaNN/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedAriaNN/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_ariann,
  author       = {Xu, Hao},
  title        = {{Verified AriaNN}: A {Lean~4} Formalization of Single-Round Masked Distributed-Comparison-Function ReLU, Matrix-Beaver Offline Preprocessing, Round-Complexity Reduction over Bit-OT Trees, and Interval-Wrap Comparison Failure Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-ariann}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *AriaNN: Low-Interaction Privacy-Preserving Deep Learning via Function Secret Sharing* by Théo Ryffel, Pierre Tholoniat, David Pointcheval, and Francis Bach (Proceedings on Privacy Enhancing Technologies — PoPETs 2022(1), pp. 291–316). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
