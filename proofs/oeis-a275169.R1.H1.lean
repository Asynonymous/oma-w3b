import OMAReductions.R_oeis_a275169_R1
import Mathlib.Tactic

/-!
# A275169, finite part: exactly 174 exceptions up to 375565

A positive integer `n ≤ 375565` is representable as `x^3 + 2*y^2 + z^2` exactly when it is
not one of the 174 listed exceptions.  The proof is a bitset sumset, checked by the Lean
kernel in one GMP-accelerated equality:

* `Sq` carries a bit at every square `z^2`, `z < 613`;
* `Yall = OR_{y < 434} (Sq <<< 2*y^2)` carries a bit at every `2*y^2 + z^2`;
* `Rbits = OR_{x < 73} (Yall <<< x^3)` carries a bit at every `x^3 + 2*y^2 + z^2`;
  overflow bits beyond 375565 are cut by `fullMask`;
* `expected = fullMask ^^^ missBits` is the full mask with the 174 exception bits cleared.

`bitsEq : Rbits &&& fullMask = expected` is decided by the kernel (about 1100 big-integer
operations).  `testBit` bookkeeping (one fold lemma and its applications) turns the bit
equality into the set identity `{n : 0 < n ≤ 375565, not representable} = missList`; the
cardinality and the last term follow from the list lemmas.
-/

namespace OMA.R_oeis_a275169_Sol

/-- A representation of `n ≤ 375565` has `x < 73`. -/
lemma lt73 {x n : Nat} (hn : n ≤ 375565) (h : x ^ 3 ≤ n) : x < 73 := by
  have h73 : (73 : Nat) ^ 3 = 389017 := by norm_num
  by_contra hx
  have hge : 73 ≤ x := by omega
  have h1 : (73 : Nat) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hge 3
  omega

/-- A representation of `n ≤ 375565` has `y < 434`. -/
lemma lt434 {y n : Nat} (hn : n ≤ 375565) (h : 2 * y ^ 2 ≤ n) : y < 434 := by
  have h434 : 2 * (434 : Nat) ^ 2 = 376712 := by norm_num
  by_contra hy
  have hge : 434 ≤ y := by omega
  have h1 : 2 * (434 : Nat) ^ 2 ≤ 2 * y ^ 2 := by nlinarith [hge]
  omega

/-- A representation of `n ≤ 375565` has `z < 613`. -/
lemma lt613 {z n : Nat} (hn : n ≤ 375565) (h : z ^ 2 ≤ n) : z < 613 := by
  have h613 : (613 : Nat) ^ 2 = 375769 := by norm_num
  by_contra hz
  have hge : 613 ≤ z := by omega
  have h1 : (613 : Nat) ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hge 2
  omega

def missList : List Nat :=
  [15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183, 245, 309, 311, 335, 372, 373, 398,
    405, 421, 437, 447, 501, 565, 573, 629, 636, 645, 655, 693, 757, 791, 807, 820, 821, 853,
    869, 885, 888, 949, 967, 1013, 1045, 1077, 1141, 1205, 1223, 1269, 1271, 1303, 1461,
    1555, 1591, 1613, 1653, 2087, 2101, 2255, 2421, 2612, 2631, 2661, 2887, 2959, 3023, 3125,
    3303, 3445, 3535, 3557, 3661, 3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495, 4668,
    4887, 5053, 5357, 5524, 6159, 6245, 6287, 6439, 6605, 6703, 6735, 7119, 7141, 7439,
    7591, 7853, 7951, 8021, 8191, 8231, 8399, 8583, 8709, 8933, 9191, 9365, 9829, 9933,
    10074, 10277, 10479, 11549, 11621, 12468, 12517, 13413, 13621, 14799, 15205, 15527,
    15959, 16101, 16549, 16679, 17919, 18047, 18381, 18453, 18789, 19237, 19655, 20775,
    21477, 22023, 22373, 24375, 27357, 27749, 28415, 31461, 33573, 33791, 35125, 35498,
    37199, 48413, 48693, 52157, 53591, 60341, 61599, 67367, 70421, 71573, 72031, 79911,
    85877, 87781, 90663, 94053, 105223, 118399, 125607, 154909, 169485, 174693, 183877,
    201319, 202805, 243879, 248359, 345311, 375565]

def missFinset : Finset Nat := missList.toFinset

set_option maxRecDepth 20000 in
lemma miss_bounds : missList.all (fun v => decide (0 < v ∧ v ≤ 375565)) = true := by decide

set_option maxRecDepth 20000 in
lemma miss_len : missList.length = 174 := by decide

set_option maxRecDepth 20000 in
lemma miss_nodup : missList.Nodup := by decide

set_option maxRecDepth 20000 in
lemma miss_mem_last : 375565 ∈ missList := by decide

/-! ## The bitset certificate -/

/-- Bits at every square `z^2` with `z < 613`. -/
def Sq : Nat := (List.range 613).foldl (fun a z => a ||| Nat.shiftLeft 1 (z * z)) 0

/-- Bits at every `2*y^2 + z^2` with `y < 434`, `z < 613`. -/
def Yall : Nat := (List.range 434).foldl (fun a y => a ||| Nat.shiftLeft Sq (2 * (y * y))) 0

/-- Bits at every `x^3 + 2*y^2 + z^2` with `x < 73`, `y < 434`, `z < 613`. -/
def Rbits : Nat := (List.range 73).foldl (fun acc x => acc ||| Nat.shiftLeft Yall (x * x * x)) 0

/-- Bits `1` through `375565`. -/
def fullMask : Nat := 2 * (Nat.shiftLeft 1 375565 - 1)

/-- The bits of the 174 exceptions. -/
def missBits : Nat := missList.foldl (fun acc v => acc ||| Nat.shiftLeft 1 v) 0

/-- The expected pattern: every position in `[1, 375565]` except the exceptions. -/
def expected : Nat := fullMask ^^^ missBits

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
/-- The kernel-decided certificate: the sumset matches the expected pattern exactly. -/
lemma bitsEq : Rbits &&& fullMask = expected := by decide

/-! ## testBit bookkeeping -/

lemma testBit_shiftLeft' (x s j : Nat) :
    Nat.testBit (Nat.shiftLeft x s) j = (decide (s ≤ j) && Nat.testBit x (j - s)) :=
  Nat.testBit_shiftLeft x

lemma shiftLeft_double (n m : Nat) : Nat.shiftLeft (2 * n) m = 2 * Nat.shiftLeft n m := by
  induction m generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show Nat.shiftLeft (2 * n) (k + 1) = Nat.shiftLeft (2 * (2 * n)) k from rfl,
      ih (2 * n),
      show Nat.shiftLeft n (k + 1) = Nat.shiftLeft (2 * n) k from rfl]

lemma shiftLeft_one_pow (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show Nat.shiftLeft 1 (k + 1) = Nat.shiftLeft 2 k from rfl,
      show Nat.shiftLeft 2 k = 2 * Nat.shiftLeft 1 k from shiftLeft_double 1 k,
      ih, Nat.pow_succ']

lemma testBit_one' (j : Nat) : Nat.testBit 1 j = decide (j = 0) := by
  have h := Nat.testBit_two_pow_sub_one 1 j
  rw [show ((2 : Nat) ^ 1 - 1) = 1 from by norm_num] at h
  rw [h]
  by_cases hj : j = 0
  · subst hj
    simp
  · have hpos : ¬ (j < 1) := by omega
    rw [decide_eq_false hpos, decide_eq_false hj]

lemma testBit_zero_left (m : Nat) : Nat.testBit 0 m = false := by simp [Nat.testBit]

lemma testBit_one_shift (k j : Nat) : Nat.testBit (Nat.shiftLeft 1 k) j = decide (j = k) := by
  rw [testBit_shiftLeft']
  by_cases h : k ≤ j
  · rw [decide_eq_true h, Bool.true_and, testBit_one']
    have h0 : j - k = 0 ↔ j = k := by omega
    simp only [h0]
  · rw [decide_eq_false (by omega : ¬ k ≤ j), Bool.false_and]
    have hjk : ¬ (j = k) := by omega
    rw [decide_eq_false hjk]

/-- Folding `acc ||| shiftLeft (S z) (g z)` over a list sets, at position `m`, exactly the
bits of `a` plus one for each `z` in the list with `g z ≤ m` and bit `m - g z` of `S z`. -/
lemma foldl_or_shift (l : List Nat) (S : Nat → Nat) (g : Nat → Nat) (m : Nat) (a : Nat) :
    Nat.testBit (l.foldl (fun acc z => acc ||| Nat.shiftLeft (S z) (g z)) a) m = true ↔
      Nat.testBit a m = true ∨ ∃ z ∈ l, g z ≤ m ∧ Nat.testBit (S z) (m - g z) = true := by
  induction l generalizing a with
  | nil => simp [List.foldl]
  | cons w rest ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro (h | ⟨z, hz, hle, hbit⟩)
      · rw [Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h | h
        · exact Or.inl h
        · rw [testBit_shiftLeft', Bool.and_eq_true, decide_eq_true_eq] at h
          exact Or.inr ⟨w, List.mem_cons_self .., h.1, h.2⟩
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hle, hbit⟩
    · rintro (h | ⟨z, hz, hle, hbit⟩)
      · refine Or.inl ?_
        rw [Nat.testBit_or, Bool.or_eq_true]
        exact Or.inl h
      · rcases List.mem_cons.mp hz with rfl | hz'
        · refine Or.inl ?_
          rw [Nat.testBit_or, Bool.or_eq_true]
          refine Or.inr ?_
          rw [testBit_shiftLeft', Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hle, hbit⟩
        · exact Or.inr ⟨z, hz', hle, hbit⟩

/-- The squares pattern: bit `m` of `Sq` is set exactly when `m = z * z` for some `z < 613`. -/
lemma testBit_Sq (m : Nat) : Nat.testBit Sq m = true ↔ ∃ z : Nat, z < 613 ∧ m = z * z := by
  unfold Sq
  rw [foldl_or_shift (List.range 613) (fun _ => 1) (fun z => z * z) m 0]
  constructor
  · rintro (h | ⟨z, hz, hle, hbit⟩)
    · rw [testBit_zero_left] at h
      exact absurd h (by simp)
    · rw [testBit_one', decide_eq_true_eq] at hbit
      exact ⟨z, List.mem_range.mp hz, by omega⟩
  · rintro ⟨z, hz, hm⟩
    refine Or.inr ⟨z, List.mem_range.mpr hz, by omega, ?_⟩
    rw [testBit_one']
    exact decide_eq_true (by omega)

/-- Bit `m` of `Yall` is set exactly when `m = 2*y*y + z*z` for some `y < 434`, `z < 613`. -/
lemma testBit_Yall (m : Nat) :
    Nat.testBit Yall m = true ↔
      ∃ y : Nat, y < 434 ∧ ∃ z : Nat, z < 613 ∧ m = 2 * (y * y) + z * z := by
  unfold Yall
  rw [foldl_or_shift (List.range 434) (fun _ => Sq) (fun y => 2 * (y * y)) m 0]
  constructor
  · rintro (h | ⟨y, hy, hle, hbit⟩)
    · rw [testBit_zero_left] at h
      exact absurd h (by simp)
    · obtain ⟨z, hz, hmz⟩ := (testBit_Sq (m - 2 * (y * y))).mp hbit
      exact ⟨y, List.mem_range.mp hy, z, hz, by omega⟩
  · rintro ⟨y, hy, z, hz, hm⟩
    refine Or.inr ⟨y, List.mem_range.mpr hy, by omega, ?_⟩
    exact (testBit_Sq (m - 2 * (y * y))).mpr ⟨z, hz, by omega⟩

/-- Bit `n` of `Rbits` is set exactly when `n = x*x*x + 2*y*y + z*z` for some
`x < 73`, `y < 434`, `z < 613`. -/
lemma testBit_Rbits (n : Nat) :
    Nat.testBit Rbits n = true ↔
      ∃ x : Nat, x < 73 ∧ ∃ y : Nat, y < 434 ∧ ∃ z : Nat, z < 613 ∧
        n = x * x * x + 2 * (y * y) + z * z := by
  unfold Rbits
  rw [foldl_or_shift (List.range 73) (fun _ => Yall) (fun x => x * x * x) n 0]
  constructor
  · rintro (h | ⟨x, hx, hle, hbit⟩)
    · rw [testBit_zero_left] at h
      exact absurd h (by simp)
    · obtain ⟨y, hy, z, hz, hmeq⟩ := (testBit_Yall (n - x * x * x)).mp hbit
      refine ⟨x, List.mem_range.mp hx, y, hy, z, hz, ?_⟩
      have h1 : x * x * x ≤ n := hle
      omega
  · rintro ⟨x, hx, y, hy, z, hz, hm⟩
    refine Or.inr ⟨x, List.mem_range.mpr hx, by omega, ?_⟩
    exact (testBit_Yall (n - x * x * x)).mpr ⟨y, hy, z, hz, by omega⟩

/-- Bit `v` of `missBits` is set exactly when `v` is one of the 174 exceptions. -/
lemma testBit_missBits (v : Nat) : Nat.testBit missBits v = true ↔ v ∈ missList := by
  unfold missBits
  rw [foldl_or_shift missList (fun _ => 1) (fun w => w) v 0]
  constructor
  · rintro (h | ⟨w, hw, hle, hvw⟩)
    · rw [testBit_zero_left] at h
      exact absurd h (by simp)
    · rw [testBit_one', decide_eq_true_eq] at hvw
      have hle : w ≤ v := hle
      have hvw2 : v = w := by omega
      subst hvw2
      exact hw
  · intro hv
    refine Or.inr ⟨v, hv, le_refl v, ?_⟩
    rw [testBit_one']
    exact decide_eq_true (Nat.sub_self v)

/-- The all-ones pattern below bit `K`. -/
lemma testBit_shiftLeft_one_sub (K j : Nat) :
    Nat.testBit (Nat.shiftLeft 1 K - 1) j = decide (j < K) := by
  rw [shiftLeft_one_pow, Nat.testBit_two_pow_sub_one]

/-- `fullMask` has every bit from `1` to `375565` set. -/
lemma testBit_fullMask (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 375565) :
    Nat.testBit fullMask n = true := by
  have h2M : fullMask = Nat.shiftLeft (Nat.shiftLeft 1 375565 - 1) 1 := rfl
  have hlt : n - 1 < 375565 := by omega
  rw [h2M, testBit_shiftLeft', testBit_shiftLeft_one_sub, decide_eq_true hlt, Bool.and_true,
    decide_eq_true h1]

/-- A `Bool` equals `decide p` exactly when `b = true ↔ p`. -/
lemma bool_decide_of_iff {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) :
    b = decide p := by
  by_cases hb : b = true
  · rw [hb, decide_eq_true (h.1 hb)]
  · by_cases hp : p
    · exact absurd (h.mpr hp) hb
    · have hb2 : b = false := Bool.eq_false_iff.mpr hb
      rw [hb2, decide_eq_false hp]

/-- With the bounds out of the way, representability is representability. -/
lemma repr_bounds_iff (n : Nat) (hn : n ≤ 375565) :
    (∃ x : Nat, x < 73 ∧ ∃ y : Nat, y < 434 ∧ ∃ z : Nat, z < 613 ∧
      n = x * x * x + 2 * (y * y) + z * z) ↔
      ∃ x y z : Nat, n = x * x * x + 2 * (y * y) + z * z := by
  constructor
  · rintro ⟨x, -, y, -, z, -, h⟩
    exact ⟨x, y, z, h⟩
  · rintro ⟨x, y, z, h⟩
    have hx : x * x * x ≤ n := by omega
    have hy : 2 * (y * y) ≤ n := by omega
    have hz : z * z ≤ n := by omega
    have hx3 : x ^ 3 = x * x * x := by ring
    have hy2 : y ^ 2 = y * y := by ring
    have hz2 : z ^ 2 = z * z := by ring
    exact ⟨x, lt73 hn (by rw [hx3]; exact hx), y, lt434 hn (by rw [hy2]; exact hy),
      z, lt613 hn (by rw [hz2]; exact hz), h⟩

/-- The two syntactic forms of the representation statement agree. -/
lemma repr_forms_iff (n : Nat) :
    (∃ x y z : Nat, n = x * x * x + 2 * (y * y) + z * z) ↔
      ∃ x y z : Nat, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  constructor
  · rintro ⟨x, y, z, h⟩
    exact ⟨x, y, z, by rw [h]; ring⟩
  · rintro ⟨x, y, z, h⟩
    exact ⟨x, y, z, by rw [h]; ring⟩

/-- For `1 ≤ n ≤ 375565`: representable at `n` iff `n` is not one of the 174 exceptions. -/
lemma repr_iff_not_miss (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 375565) :
    (∃ x y z : Nat, n = x ^ 3 + 2 * y ^ 2 + z ^ 2) ↔ ¬ (n ∈ missList) := by
  have hmask : Nat.testBit (Rbits &&& fullMask) n = Nat.testBit Rbits n := by
    rw [Nat.testBit_and, testBit_fullMask n h1 h2, Bool.and_true]
  have hexp : Nat.testBit (Rbits &&& fullMask) n = !decide (n ∈ missList) := by
    rw [bitsEq, expected, Nat.testBit_xor, testBit_fullMask n h1 h2, Bool.true_xor,
      bool_decide_of_iff (testBit_missBits n)]
  have h3 : Nat.testBit Rbits n = !decide (n ∈ missList) := hmask ▸ hexp
  constructor
  · intro hr
    have hbit := (testBit_Rbits n).mpr
      ((repr_bounds_iff n h2).mpr ((repr_forms_iff n).mpr hr))
    rw [h3] at hbit
    have hdec : decide (n ∈ missList) = false := by
      cases hd : decide (n ∈ missList) with
      | false => rfl
      | true => rw [hd] at hbit; simp at hbit
    rw [decide_eq_false_iff_not] at hdec
    exact hdec
  · intro hm
    have hdec : decide (n ∈ missList) = false := decide_eq_false hm
    have hbit : Nat.testBit Rbits n = true := by rw [h3, hdec, Bool.not_false]
    exact (repr_forms_iff n).mp
      ((repr_bounds_iff n h2).mp ((testBit_Rbits n).mp hbit))

end OMA.R_oeis_a275169_Sol

open OMA.R_oeis_a275169_Sol in
theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := by
  have hset : {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2}
      = (missFinset : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, missFinset, List.mem_toFinset]
    constructor
    · rintro ⟨h0, hle, hrepr⟩
      by_contra hmem
      exact hrepr ((repr_iff_not_miss n h0 hle).mpr hmem)
    · rintro hmem
      have hb := miss_bounds
      simp only [List.all_eq_true, decide_eq_true_eq] at hb
      have h0hle := hb n hmem
      refine ⟨h0hle.1, h0hle.2, fun hex => (repr_iff_not_miss n h0hle.1 h0hle.2).mp hex hmem⟩
  refine ⟨?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset, missFinset, List.toFinset_card_of_nodup miss_nodup,
      miss_len]
  · intro hex
    exact (repr_iff_not_miss 375565 (by norm_num) (by norm_num)).mp hex miss_mem_last
