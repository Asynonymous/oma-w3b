import OMAReductions.R_oeis_a047949_R3

-- Step oeis-a047949.R3.H1: hypothesis H1 of reduction oeis-a047949.R3
-- Credit: @Asynonymous
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 20000 →     ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem OMA.solution : OMA.R_oeis_a047949_R3.H1 :=
  OMA.R_oeis_a047949_R3.H1_proof

