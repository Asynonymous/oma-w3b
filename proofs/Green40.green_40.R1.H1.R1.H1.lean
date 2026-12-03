import OMAReductions.R_Green40_green_40_R1_H1_R1

-- Step Green40.green_40.R1.H1.R1.H1: hypothesis H1 of reduction Green40.green_40.R1.H1.R1
-- Credit: @Asynonymous
-- The covering bound passes through the infimum defining minDensityFinset and the liminf
-- defining f_tilde, and then to the nhds-top filter.

open Filter Topology
open scoped ENNReal

theorem OMA.solution : OMA.R_Green40_green_40_R1_H1_R1.H1 := by
  intro h
  apply ENNReal.tendsto_nhds_top_iff_nat.mpr
  intro k
  let M : ℕ := k + 1
  obtain ⟨R, hR⟩ := h M
  apply eventually_atTop.mpr
  refine ⟨R, fun r hr => ?_⟩
  obtain ⟨N, hN⟩ := hR r hr
  have hdens : ∀ᶠ n : ℕ in atTop, (M : ℝ≥0∞) ≤ Green40.minDensityFinset n r := by
    filter_upwards [eventually_ge_atTop N] with n hn
    refine le_iInf₂ fun V hV => ?_
    have hcost : (M : ℝ≥0∞) * (2 ^ n : ℝ≥0∞) ≤
        (V.card : ℝ≥0∞) * (Nat.card (Green40.hammingBall n r) : ℝ≥0∞) := by
      exact_mod_cast hN n hn V hV
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
    exact hcost
  have hfin : (M : ℝ≥0∞) ≤ Green40.f_tilde r := by
    unfold Green40.f_tilde
    exact le_liminf_of_le (by isBoundedDefault) hdens
  have hk : (k : ℝ≥0∞) < (M : ℝ≥0∞) := by
    exact_mod_cast Nat.lt_succ_self k
  exact hk.trans_le hfin
