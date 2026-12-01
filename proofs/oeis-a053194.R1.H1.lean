import OMAReductions.R_oeis_a053194_R1

-- Step oeis-a053194.R1.H1: hypothesis H1 of reduction oeis-a053194.R1
-- Credit: @Asynonymous
-- If c = cototient k = k - φ(k) > 1 and p = k.minFac is the smallest prime factor of k,
-- then the multiples of p in [0,k) are k/p in number and none is coprime to k, so
-- φ(k) ≤ k - k/p, i.e. c ≥ k/p. Also k ≠ p (else c = 1), and since the least prime factor
-- of k/p divides k we get p ≤ k/p, so k = p·(k/p) ≥ p². Hence c ≥ k/p ≥ p and c·p ≥ k,
-- giving c² ≥ c·p ≥ k.
-- If c² = k, then c·p ≥ c² forces c ≤ p, so c = p; then (cototient k).Prime = p.Prime.

namespace OMA.R_oeis_a053194_R1

open OMA.S_oeis_a053194

private lemma card_multiples_of_minFac {k p : ℕ} (hk2 : 2 ≤ k) (hp : p = k.minFac) :
    ((Finset.range k).filter fun x => p ∣ x).card = k / p := by
  have hpk : p ∣ k := by subst hp; exact Nat.minFac_dvd k
  have h2p : 2 ≤ p := by
    subst hp
    exact (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hp0 : 0 < p := by omega
  have h6 : p * (k / p) = k := Nat.mul_div_cancel' hpk
  have hMeq : (Finset.range k).filter fun x => p ∣ x
      = Finset.image (fun j : ℕ => p * j) (Finset.range (k / p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, j, hj, rfl⟩
      have hprod : p * j < p * (k / p) := by omega
      exact ⟨j, Nat.lt_of_mul_lt_mul_left hprod, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hlt : p * j < p * (k / p) := Nat.mul_lt_mul_of_pos_left hj hp0
      refine ⟨?_, ?_⟩
      · omega
      · exact Nat.dvd_mul_right p j
  rw [hMeq, Finset.card_image_of_injOn]
  · simp
  · intro j _ j' _ h
    have h1 : p * j = p * j' := h
    exact (Nat.mul_right_inj (by omega : p ≠ 0)).mp h1

private lemma totient_add_kdiv_le_minFac {k p : ℕ} (hk2 : 2 ≤ k) (hp : p = k.minFac) :
    Nat.totient k + k / p ≤ k := by
  have hpk : p ∣ k := by subst hp; exact Nat.minFac_dvd k
  have h2p : 2 ≤ p := by
    subst hp
    exact (Nat.minFac_prime (by omega : k ≠ 1)).two_le
  have hM : ((Finset.range k).filter fun x => p ∣ x).card = k / p :=
    card_multiples_of_minFac hk2 hp
  have ht : Nat.totient k = ((Finset.range k).filter fun x => k.Coprime x).card := rfl
  set C := (Finset.range k).filter fun x => k.Coprime x with hC
  set M := (Finset.range k).filter fun x => p ∣ x with hMset
  have hdisj : Disjoint C M := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxc hxm
    simp only [hC, hMset, Finset.mem_filter, Finset.mem_range] at hxc hxm
    have h1 : p ∣ Nat.gcd k x := Nat.dvd_gcd hpk hxm.2
    have h2 : Nat.gcd k x = 1 := hxc.2
    have h3 : p ∣ (1 : ℕ) := by rw [h2] at h1; exact h1
    have h4 : p ≤ 1 := Nat.le_of_dvd (by norm_num) h3
    omega
  have hsub : (C ∪ M : Finset ℕ) ⊆ Finset.range k := by
    intro x hx
    simp only [Finset.mem_union, hC, hMset, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with h | h
    · exact Finset.mem_range.mpr h.1
    · exact Finset.mem_range.mpr h.1
  have hcard : (C ∪ M : Finset ℕ).card = C.card + M.card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (C ∪ M : Finset ℕ).card ≤ (Finset.range k).card := Finset.card_le_card hsub
  rw [Finset.card_range, hcard, hM] at hle
  rw [← ht] at hle
  exact hle

end OMA.R_oeis_a053194_R1

open OMA.S_oeis_a053194

theorem OMA.solution : OMA.R_oeis_a053194_R1.H1 := by
  intro k hc
  have hcd : cototient k = k - Nat.totient k := rfl
  have htot : Nat.totient k ≤ k := Nat.totient_le k
  have hk2 : 2 ≤ k := by omega
  have hpk : k.minFac ∣ k := Nat.minFac_dvd k
  have hpp : (k.minFac).Prime := Nat.minFac_prime (by omega : k ≠ 1)
  have h2p : 2 ≤ k.minFac := hpp.two_le
  have hkey : k / k.minFac ≤ cototient k := by
    have h1 := OMA.R_oeis_a053194_R1.totient_add_kdiv_le_minFac hk2 rfl
    omega
  have hkne : k ≠ k.minFac := by
    intro h
    have hφ : Nat.totient k.minFac = k.minFac - 1 := Nat.totient_prime hpp
    have htwo : Nat.totient k = k - 1 := by
      rw [h]
      exact hφ
    omega
  have hpk1 : 2 ≤ k / k.minFac := by
    rcases Nat.lt_or_ge (k / k.minFac) 2 with h | h
    · have hpos : 1 ≤ k / k.minFac :=
        Nat.div_pos (Nat.minFac_le (by omega : 0 < k)) (by omega : 0 < k.minFac)
      have hone : k / k.minFac = 1 := by omega
      have hprod : k.minFac * (k / k.minFac) = k := Nat.mul_div_cancel' hpk
      rw [hone] at hprod
      exact absurd (show k.minFac = k by simpa using hprod) (Ne.symm hkne)
    · exact h
  have hp_le_div : k.minFac ≤ k / k.minFac := by
    have hq : (k / k.minFac).minFac ∣ k :=
      dvd_trans (Nat.minFac_dvd (k / k.minFac)) (Nat.div_dvd_of_dvd hpk)
    have hq2 : (k / k.minFac).minFac ≤ k / k.minFac :=
      Nat.minFac_le (by omega : 0 < k / k.minFac)
    have hq3 : k.minFac ≤ (k / k.minFac).minFac :=
      Nat.minFac_le_of_dvd
        ((Nat.minFac_prime (by omega : k / k.minFac ≠ 1)).two_le) hq
    omega
  have hp_le_c : k.minFac ≤ cototient k := by omega
  have h1 : k ≤ cototient k * k.minFac := by
    calc k = k.minFac * (k / k.minFac) := (Nat.mul_div_cancel' hpk).symm
      _ = k / k.minFac * k.minFac := Nat.mul_comm _ _
      _ ≤ cototient k * k.minFac := Nat.mul_le_mul_right _ hkey
  rw [Nat.pow_two]
  refine ⟨?_, ?_⟩
  · -- k ≤ cototient k * cototient k
    calc k ≤ cototient k * k.minFac := h1
      _ ≤ cototient k * cototient k := Nat.mul_le_mul_left _ hp_le_c
  · -- k = cototient k * cototient k → (cototient k).Prime
    intro hkeq
    have hcpos : 0 < cototient k := by omega
    have hcpge : cototient k * cototient k ≤ cototient k * k.minFac := by omega
    have hpge : cototient k ≤ k.minFac := Nat.le_of_mul_le_mul_left hcpge hcpos
    have hceq : k.minFac = cototient k := le_antisymm hp_le_c hpge
    rw [← hceq]
    exact hpp
