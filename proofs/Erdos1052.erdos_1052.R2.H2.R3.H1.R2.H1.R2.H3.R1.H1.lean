import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R1.H1 := by
  intro c a S hodd ha hS hbal
  have hc1 : 0 < c := by rcases hodd with ⟨k, hk⟩; omega
  have hc0 : c ≠ 0 := ne_of_gt hc1
  have hpow : (2:ℕ) ^ a = 2 * 2 ^ (a - 1) := by
    have h1 : (2:ℕ) ^ a = 2 ^ ((a - 1) + 1) := by rw [Nat.add_comm]; congr 1; omega
    rw [h1, pow_succ']
  have hd2 : 2 ∣ 2 ^ a * c := ⟨2 ^ (a - 1) * c, by rw [hpow]; ring⟩
  have hpne : ∀ p ∈ S, p ≠ 2 := fun p hp he => (hS p hp).2 (he ▸ hd2)
  have hpf2 : ∀ p ∈ S, p.factorization 2 = 0 := fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd (fun hd =>
      have hp2 : p = 2 := (hS p hp).1.even_iff.mp (even_iff_two_dvd.mpr hd)
      hpne p hp hp2)
  set L : ℕ := ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) with hLdef
  set M : ℕ := ∏ p ∈ S, (1 + p) with hMdef
  set P : ℕ := ∏ p ∈ S, p with hPdef
  have hL0 : L ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by simp)
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by simp)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hbc0 : 2 ^ a * c ≠ 0 := mul_ne_zero (pow_ne_zero a two_ne_zero) hc0
  have key : (L * M).factorization = ((2 * (2 ^ a * c)) * P).factorization := by rw [hbal]
  have hM2 : M.factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [hMdef, Nat.factorization_prod (fun p _ => by simp), Finset.sum_apply']
  have hP2 : P.factorization 2 = 0 := by
    have e4 := DFunLike.congr_fun (Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero)) 2
    rw [Finset.sum_apply'] at e4
    rw [e4, Finset.sum_eq_zero (fun p hp => hpf2 p hp)]
  have hR : (2 * (2 ^ a * c)).factorization 2 = 1 + a := by
    have e2 := DFunLike.congr_fun (Nat.factorization_mul two_ne_zero hbc0) 2
    have e3 := DFunLike.congr_fun (Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0) 2
    simp only [Finsupp.coe_add, Pi.add_apply] at e2 e3
    have h22 : (2:ℕ).factorization 2 = 1 := @Nat.factorization_pow_self 2 1 Nat.prime_two
    have hPa : ((2:ℕ) ^ a).factorization 2 = a := @Nat.factorization_pow_self 2 a Nat.prime_two
    have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      rcases hodd with ⟨k, hk⟩
      rintro ⟨m, hm⟩
      omega)
    linarith
  have hrhs : ((2 * (2 ^ a * c)) * P).factorization 2 = a + 1 := by
    have e := DFunLike.congr_fun (Nat.factorization_mul (mul_ne_zero two_ne_zero hbc0) hP0) 2
    simp only [Finsupp.coe_add, Pi.add_apply] at e
    rw [hP2] at e
    linarith
  have keyL : (L * M).factorization 2 = L.factorization 2 + M.factorization 2 := by
    have h := DFunLike.congr_fun (Nat.factorization_mul hL0 hM0) 2
    simpa only [Finsupp.coe_add, Pi.add_apply] using h
  have key2 : (L * M).factorization 2 = ((2 * (2 ^ a * c)) * P).factorization 2 :=
    DFunLike.congr_fun key 2
  rw [← hM2, ← keyL, key2, hrhs]
