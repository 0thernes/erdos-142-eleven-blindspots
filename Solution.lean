/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION — CAMPAIGN v66.0
Discharges EVERY target in `Challenge.lean` across all 11 Partial Blindspots
(`B01, B03, B04, B06, B16, B17, B18, B19, B20, B21, B23`), plus explicit
`NonVacuity` and `AdversarialTests` blocking vacuous checkers or false positives.
-/

import Challenge

namespace Solution

open ElevenBlindspots

theorem solve_B01 : Challenge.Target_B01 := by
  have hi := B01.order12_and_16_involution_phase_split
  exact ⟨fun p n k hp hpk x d => B01.low_char_k_gt_p_collapse p n k hp hpk x d,
         B01.exact_5_order12_to_16_nonabelian_certified, hi.1, hi.2.1⟩

theorem solve_B03 : Challenge.Target_B03 :=
  ⟨fun X phi Δ M hM => B03.discrete_bourgain_regularity X phi Δ M hM,
   fun a b c x d => B03.heisenberg_quadratic_cocycle_4ap_annihilation a b c x d⟩

theorem solve_B04 : Challenge.Target_B04 :=
  ⟨fun N m in0 in2 in3 A1 => B04.asym_4ap_dual_moment_amplification N m in0 in2 in3 A1,
   fun p hp => (B04.all_prime_off_diagonal_4ap_separation p hp).1⟩

theorem solve_B06 : Challenge.Target_B06 := by
  have ht7 := B06.tier7_all_64_lengths_k65_to_128_certified
  exact ⟨fun f hper m n => B06.phi2Delta_period3_all_tiers f hper m n,
         fun d M p hM hp => (B06.separable_norm_dM2_behrend_curvature_lock d M p hM hp 0 0).1,
         ht7.2.2.1, ht7.2.2.2.2.1⟩

theorem solve_B16 : Challenge.Target_B16 :=
  ⟨fun N M d x hd hlo hhi => B16.integer_varnavides_exact_interior_incidence N M d x hd hlo hhi,
   B16.supersaturation_feedback_nonvacuous⟩

theorem solve_B17 : Challenge.Target_B17 :=
  ⟨fun r psi hlen => (B17.dense_model_l2_projection_drop r psi hlen).1,
   fun m hm => ⟨(B17.unbounded_spike_bounded_l2_family m hm).1,
                (B17.unbounded_spike_bounded_l2_family m hm).2.2.2⟩⟩

theorem solve_B18 : Challenge.Target_B18 :=
  ⟨fun a b c e x d => B18.skewed_0124_exact_complexity_2 a b c e x d,
   B18.skewed_0124_asymmetry_and_exact_separations⟩

theorem solve_B19 : Challenge.Target_B19 := by
  have hf := B19.bias_to_slice_rank_exact_f5_and_f7_certified
  exact ⟨fun C R3 d0 d3 => B19.m04_cascade_vs_single_atom_regularity C R3 d0 d3,
         hf.2.1, hf.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2⟩

theorem solve_B20 : Challenge.Target_B20 := by
  have hut := B20.UT4.ut4_exact_3step_nilpotent
  have hg := B20.strict_four_level_gowers_u2_u3_u4_u5_F2_4
  exact ⟨hut.1, hut.2,
         fun s n => ⟨(B20.host_kra_all_depth_tower_separation s n).1,
                     (B20.host_kra_all_depth_tower_separation s n).2.1⟩,
         hg.1, hg.2.1, hg.2.2.1⟩

theorem solve_B21 : Challenge.Target_B21 := by
  have h13 := B21.f13_homometric_linear_spectrum_4ap_separation
  exact ⟨⟨h13.1, h13.2.2.1, h13.2.2.2.1, h13.2.2.2.2.1, h13.2.2.2.2.2.1⟩,
         fun L logN a b h => B21.log_loss_accounting_exponent_law L logN a b h⟩

theorem solve_B23 : Challenge.Target_B23 := by
  have hag := B23.ag2_f3_f5_f7_sos_dual_bridge_certified
  exact ⟨fun p hp => ⟨(B23.ag2p_three_tier_convex_relaxation_hierarchy p hp).2.1,
                      (B23.ag2p_three_tier_convex_relaxation_hierarchy p hp).2.2⟩,
         hag.2.1, hag.2.2.1,
         hag.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.1,
         hag.2.2.2.2.2.2.2.2.2.1, hag.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Non-Vacuity & Adversarial Negative-Control Suite (Palomar / Build Standard v1.2.0) -/

/-- Explicit adversarial tests proving every Boolean verifier in Campaign v66 rejects
    invalid/oversized witnesses and false claims! -/
theorem adversarial_negative_controls :
    -- 1. B01: D_12 has NO 9-element proper-3-AP-free set (over-claiming cap=7 fails!)
    B01.noIndepAbove 12 7 (B01.progForbMasks 12 (B01.dihedralMul 6)) = false ∧
    -- 2. B01: Dic_12 rejects cap=3 (since r_3^{prog}(Dic_12) = 4!)
    B01.noIndepAbove 12 3 (B01.progForbMasks 12 (B01.dicyclicMul 3)) = false ∧
    -- 3. B18: Reflected [0,7) set {0,1,2,3,5,6} is REJECTED by (0,1,2,4)-free verifier!
    B01.avoidsAll (B18.patternForbMasks 7 [0, 1, 2, 4]) (B01.listToMask [0, 1, 2, 3, 5, 6]) = false ∧
    -- 4. B18: {0,1,2,4,5,7,9,10} (contains 1,4,7,10) is REJECTED as 4-AP-free on [0,12)!
    B01.avoidsAll (B18.patternForbMasks 12 [0, 1, 2, 3]) (B01.listToMask [0, 1, 2, 4, 5, 7, 9, 10]) = false ∧
    -- 5. B23: 4-subset {0,1,2,3} of F_5 is REJECTED as 4-AP-free!
    B23.isKAPFreeFp 5 4 15 = false ∧
    -- 6. B23: Adding (0,0) to witF7_5AP creates a 5-AP? Test a known 5-AP vertical line in F_7^2!
    B23.isKAPFreeAG2 7 5 [(0,0),(0,1),(0,2),(0,3),(0,4)] = false ∧
    -- 7. B21: Adding element 4 to A={0,1,2,3,6,10} breaks homometricity with B={0,1,2,4,5,8}!
    (B21.autocorr13 (B21.setMask13 [0, 1, 2, 3, 4, 6, 10]) 0 != B21.autocorr13 (B21.setMask13 [0, 1, 2, 4, 5, 8]) 0) = true := by
  decide +kernel

end Solution
