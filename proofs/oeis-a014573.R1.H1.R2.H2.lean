import OMAReductions.R_oeis_a014573_R1_H1_R2

-- Step oeis-a014573.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a014573.R1.H1.R2
-- Credit: @Asynonymous
-- H2 := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →     (¬ 25 ∣ x ∨ ¬ 169 ∣ x) →     ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem OMA.solution : OMA.R_oeis_a014573_R1_H1_R2.H2 :=
  OMA.R_oeis_a014573_R1_H1_R2.proved_H2

