import OMAStatements.S_oeis_a353709

-- Reduction oeis-a353709.R1 of A353709: a(0)=0, a(1)=1; thereafter a(n) = smallest nonnegative integer not among the earlier terms of the sequence such that a(n) and a(n-1), a(n-2) share no 1-bits.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A353709 (`Function.Bijective a`)

We prove directly that:
* `a` is injective (`Function.Injective a`), `a 0 = 0`, `a 1 = 1`, and for all `k`,
  `a (k + 2) &&& a (k + 1) = 0` and `a (k + 2) &&& a k = 0`.
* Every power of two `2 ^ b` lies in the range of `a`: by injectivity, after some index `K ≥ 2`
  every `a n` with `n ≥ K` exceeds `2 ^ b`; since no two of three consecutive terms can share bit
  `b`, one of `(a (K + 1), a (K + 2))` or `(a (K + 2), a (K + 3))` has bit `b` clear in both terms,
  forcing `2 ^ b` to be chosen.

This reduces `Function.Bijective a` to surjectivity onto the remaining nonnegative integers:
* `H1`: positive even integers that are not powers of two.
* `H2`: odd integers strictly greater than `1`.
-/

namespace OMA.R_oeis_a353709_R1

open OMA.S_oeis_a353709

/-- Surjectivity onto positive even integers that are not powers of two. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Even m → (∀ b : ℕ, m ≠ 2 ^ b) → ∃ n : ℕ, a n = m

/-- Surjectivity onto odd integers strictly greater than `1`. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → ∃ n : ℕ, a n = m

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma terms_reverse_getD_eq (i k : ℕ) (hik : i ≤ k) :
    (terms k).reverse.getD i 0 = a i := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; rfl
  | succ k ih =>
    by_cases h : i ≤ k
    · have hlen : i < (terms k).reverse.length := by
        rw [List.length_reverse, terms_length]; omega
      rw [terms, List.reverse_cons, list_getD_append_left _ _ _ _ hlen]
      exact ih h
    · have hi : i = k + 1 := by omega
      subst hi; rfl

lemma terms_reverse_getD_succ (k : ℕ) :
    (terms k).reverse.getD (k + 1) 0 = a (k + 1) := by
  exact terms_reverse_getD_eq (k + 1) (k + 1) le_rfl ▸ by
    have hlen : k + 1 < (terms k).reverse.length := by
      rw [List.length_reverse, terms_length]; omega
    rw [terms, List.reverse_cons, list_getD_append_left _ _ _ _ hlen]

lemma a_zero : a 0 = 0 := by
  unfold a terms; rfl

lemma a_one : a 1 = 1 := by
  unfold a
  rw [terms, List.reverse_cons, list_getD_append_left _ _ _ _ (by simp [terms])]
  rfl

lemma a_add_two (k : ℕ) : a (k + 2) = next (terms k) := by
  unfold a
  have h1 : (terms (k + 2)).reverse =
      ((terms k).reverse ++ [next (terms k)]) ++ [next (terms (k + 1))] := by
    simp [terms, List.reverse_cons]
  rw [h1]
  have hlen1 : k + 2 < ((terms k).reverse ++ [next (terms k)]).length := by
    rw [List.length_append, List.length_reverse, terms_length]; simp
  rw [list_getD_append_left _ _ _ _ hlen1]
  have hlen2 : (terms k).reverse.length ≤ k + 2 := by
    rw [List.length_reverse, terms_length]
  rw [list_getD_append_right _ _ _ _ hlen2]
  have hsub : k + 2 - (terms k).reverse.length = 0 := by
    rw [List.length_reverse, terms_length]; omega
  rw [hsub]
  rfl

lemma terms_getD_zero (k : ℕ) : (terms k).getD 0 0 = a (k + 1) := by
  cases k with
  | zero => simp [terms, a_one]
  | succ j => simp [terms, a_add_two]

lemma terms_getD_one (k : ℕ) : (terms k).getD 1 0 = a k := by
  cases k with
  | zero => simp [terms, a_zero]
  | succ j =>
    cases j with
    | zero => simp [terms, a_one]
    | succ m => simp [terms, a_add_two]

lemma a_mem_terms {i k : ℕ} (hik : i ≤ k + 1) : a i ∈ terms k := by
  rw [← List.mem_reverse]
  have hlen : i < (terms k).reverse.length := by
    rw [List.length_reverse, terms_length]; omega
  have heq : (terms k).reverse[i] = a i := by
    have hget : (terms k).reverse.getD i 0 = (terms k).reverse[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      rfl
    rw [← hget]
    by_cases h : i ≤ k
    · exact terms_reverse_getD_eq i k h
    · have hi : i = k + 1 := by omega
      subst hi
      exact terms_reverse_getD_succ k
  rw [← heq]
  exact List.getElem_mem hlen

lemma two_pow_and_eq_zero_of_lt {B y : ℕ} (hy : y < 2 ^ B) : (2 ^ B) &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
  by_cases hj : B = j
  · subst hj
    rw [Nat.testBit_eq_false_of_lt hy]
    simp
  · simp [hj]

lemma next_set_nonempty (l : List ℕ) :
    ({m : ℕ | m ∉ l ∧ m &&& l.getD 0 0 = 0 ∧ m &&& l.getD 1 0 = 0}).Nonempty := by
  set B := (l.foldl max 0) + 1
  have hle : ∀ x ∈ l, x ≤ l.foldl max 0 := by
    have hgen : ∀ (init : ℕ) (xs : List ℕ),
        init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
      intro init xs
      induction xs generalizing init with
      | nil => exact ⟨le_rfl, by simp⟩
      | cons y ys ih =>
        obtain ⟨h1, h2⟩ := ih (max init y)
        refine ⟨le_trans (le_max_left init y) h1, ?_⟩
        intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_trans (le_max_right init x) h1
        · exact h2 x hx
    exact (hgen 0 l).2
  have hlt_pow : ∀ x ∈ l, x < 2 ^ B := by
    intro x hx
    have h1 : x < B := by have := hle x hx; omega
    exact lt_trans h1 Nat.lt_two_pow_self
  have h0lt : l.getD 0 0 < 2 ^ B := by
    cases l with
    | nil => positivity
    | cons y ys => exact hlt_pow y (by simp)
  have h1lt : l.getD 1 0 < 2 ^ B := by
    cases l with
    | nil => positivity
    | cons y ys =>
      cases ys with
      | nil => positivity
      | cons z zs => exact hlt_pow z (by simp)
  refine ⟨2 ^ B, ?_, two_pow_and_eq_zero_of_lt h0lt, two_pow_and_eq_zero_of_lt h1lt⟩
  intro hmem
  exact lt_irrefl _ (hlt_pow (2 ^ B) hmem)

lemma a_add_two_spec (k : ℕ) :
    a (k + 2) ∉ terms k ∧ a (k + 2) &&& a (k + 1) = 0 ∧ a (k + 2) &&& a k = 0 := by
  rw [a_add_two, ← terms_getD_zero k, ← terms_getD_one k]
  exact Nat.sInf_mem (next_set_nonempty (terms k))

lemma a_add_two_le {k m : ℕ} (hm : m ∉ terms k)
    (h1 : m &&& a (k + 1) = 0) (h0 : m &&& a k = 0) : a (k + 2) ≤ m := by
  rw [a_add_two]
  apply Nat.sInf_le
  rw [terms_getD_zero, terms_getD_one]
  exact ⟨hm, h1, h0⟩

lemma a_injective : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    cases j with
    | zero => omega
    | succ j1 =>
      cases j1 with
      | zero =>
        have hi : i = 0 := by omega
        subst hi
        rw [a_zero, a_one] at hij
        omega
      | succ k =>
        have hmem : a i ∈ terms k := a_mem_terms (by omega)
        rw [hij] at hmem
        exact (a_add_two_spec k).1 hmem
  · rfl
  · exfalso
    cases i with
    | zero => omega
    | succ i1 =>
      cases i1 with
      | zero =>
        have hj : j = 0 := by omega
        subst hj
        rw [a_zero, a_one] at hij
        omega
      | succ k =>
        have hmem : a j ∈ terms k := a_mem_terms (by omega)
        rw [← hij] at hmem
        exact (a_add_two_spec k).1 hmem

lemma two_pow_and_eq_zero_iff (b x : ℕ) : (2 ^ b) &&& x = 0 ↔ x.testBit b = false := by
  constructor
  · intro h
    have hbit := congrArg (fun n => n.testBit b) h
    simp [Nat.testBit_and, Nat.testBit_two_pow] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hj : b = j
    · subst hj; simp [h]
    · simp [hj]

lemma testBit_false_of_and_eq_zero {x y b : ℕ} (h : x &&& y = 0) (hy : y.testBit b = true) :
    x.testBit b = false := by
  have hbit := congrArg (fun n => n.testBit b) h
  simp [Nat.testBit_and, hy] at hbit
  exact hbit

lemma two_pow_in_range (b : ℕ) : ∃ n : ℕ, a n = 2 ^ b := by
  by_contra hno
  push Not at hno
  have hfin : {n : ℕ | a n < 2 ^ b}.Finite :=
    (Set.finite_lt_nat (2 ^ b)).preimage a_injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  set K := max M 2 + 1
  have hgt : ∀ n : ℕ, K ≤ n → 2 ^ b < a n := by
    intro n hn
    have hge : 2 ^ b ≤ a n := by
      by_contra hlt
      push Not at hlt
      have : n ≤ M := hM hlt
      omega
    have hne : a n ≠ 2 ^ b := hno n
    omega
  have hnot_mem : ∀ k : ℕ, 2 ^ b ∉ terms k := by
    intro k hmem
    rw [← List.mem_reverse] at hmem
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    have hget : (terms k).reverse.getD i 0 = 2 ^ b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact heq
    have hik : i ≤ k + 1 := by
      rw [List.length_reverse, terms_length] at hi; omega
    have hai : a i = 2 ^ b := by
      by_cases h : i ≤ k
      · rw [← terms_reverse_getD_eq i k h, hget]
      · have h1 : i = k + 1 := by omega
        subst h1
        rw [← terms_reverse_getD_succ k, hget]
    exact hno i hai
  by_cases hbK : (a K).testBit b = true
  · have hK1_and : a (K + 1) &&& a K = 0 := by
      have := (a_add_two_spec (K - 1)).2.1
      rwa [show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at this
    have hK2_and : a (K + 2) &&& a K = 0 := (a_add_two_spec K).2.2
    have hf1 : (a (K + 1)).testBit b = false := testBit_false_of_and_eq_zero hK1_and hbK
    have hf2 : (a (K + 2)).testBit b = false := testBit_false_of_and_eq_zero hK2_and hbK
    have hle : a (K + 3) ≤ 2 ^ b :=
      a_add_two_le (k := K + 1) (hnot_mem (K + 1))
        ((two_pow_and_eq_zero_iff b _).mpr hf2)
        ((two_pow_and_eq_zero_iff b _).mpr hf1)
    have := hgt (K + 3) (by omega)
    omega
  · have hfK : (a K).testBit b = false := Bool.eq_false_iff.mpr hbK
    by_cases hbK1 : (a (K + 1)).testBit b = true
    · have hK2_and : a (K + 2) &&& a (K + 1) = 0 := (a_add_two_spec K).2.1
      have hK3_and : a (K + 3) &&& a (K + 1) = 0 := (a_add_two_spec (K + 1)).2.2
      have hf2 : (a (K + 2)).testBit b = false := testBit_false_of_and_eq_zero hK2_and hbK1
      have hf3 : (a (K + 3)).testBit b = false := testBit_false_of_and_eq_zero hK3_and hbK1
      have hle : a (K + 4) ≤ 2 ^ b :=
        a_add_two_le (k := K + 2) (hnot_mem (K + 2))
          ((two_pow_and_eq_zero_iff b _).mpr hf3)
          ((two_pow_and_eq_zero_iff b _).mpr hf2)
      have := hgt (K + 4) (by omega)
      omega
    · have hfK1 : (a (K + 1)).testBit b = false := Bool.eq_false_iff.mpr hbK1
      have hle : a (K + 2) ≤ 2 ^ b :=
        a_add_two_le (k := K) (hnot_mem K)
          ((two_pow_and_eq_zero_iff b _).mpr hfK1)
          ((two_pow_and_eq_zero_iff b _).mpr hfK)
      have := hgt (K + 2) (by omega)
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353709.main := by
  intro h1 h2
  refine ⟨a_injective, ?_⟩
  intro m
  by_cases hm0 : m = 0
  · exact ⟨0, hm0 ▸ a_zero⟩
  by_cases hm1 : m = 1
  · exact ⟨1, hm1 ▸ a_one⟩
  by_cases hpow : ∃ b : ℕ, m = 2 ^ b
  · obtain ⟨b, rfl⟩ := hpow
    exact two_pow_in_range b
  · push Not at hpow
    rcases Nat.even_or_odd m with hev | hodd
    · exact h1 m (by omega) hev hpow
    · exact h2 m (by omega) hodd

end OMA.R_oeis_a353709_R1
