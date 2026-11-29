import OMAStatements.S_oeis_a108069

-- Reduction oeis-a108069.R1 of A108069: Number of ordered pairs (i,j) with i>=1, j>=1 and i!*j! = n.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A108069 (`IsGreatest (Set.range a) 4`)

We prove directly that:
* `4 ∈ Set.range a`, witnessed by `a (10!) = 4` (the four ordered pairs are `(1, 10), (10, 1),
  (6, 7), (7, 6)`).
* For any `n`, if `5 ≤ a n`, then by symmetry `(i, j) ↦ (j, i)` there are at least `3` distinct
  solutions with `1 ≤ i ≤ j`. Strict monotonicity of `Nat.factorial` on `≥ 1` forces their first
  coordinates to be pairwise distinct and their second coordinates strictly decreasing, yielding
  `1 ≤ i₁ < i₂ < i₃ ≤ j₃ < j₂ < j₁` with `i₁! * j₁! = i₂! * j₂! = i₃! * j₃!`.

This reduces Kane's conjecture to ruling out such a triple of factorizations in the two cases:
* `H1`: `i₁ = 1` (a single factorial `j₁!` having two distinct nontrivial two-factorial products).
* `H2`: `2 ≤ i₁` (three distinct products of two factorials all with indices `≥ 2`).
-/

namespace OMA.R_oeis_a108069_R1

open OMA.S_oeis_a108069

/-- No factorial `j₁!` has two distinct nontrivial factorizations `i₂! * j₂! = i₃! * j₃!`. -/
def H1 : Prop := ∀ i₂ i₃ j₁ j₂ j₃ : ℕ,
    1 < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    ¬ (j₁.factorial = i₂.factorial * j₂.factorial ∧ j₁.factorial = i₃.factorial * j₃.factorial)

/-- No integer has three distinct ordered-index factorizations `i! * j!` with all indices `≥ 2`. -/
def H2 : Prop := ∀ i₁ i₂ i₃ j₁ j₂ j₃ : ℕ,
    2 ≤ i₁ → i₁ < i₂ → i₂ < i₃ → i₃ ≤ j₃ → j₃ < j₂ → j₂ < j₁ →
    ¬ (i₁.factorial * j₁.factorial = i₂.factorial * j₂.factorial ∧
       i₁.factorial * j₁.factorial = i₃.factorial * j₃.factorial)

lemma table_10_fac :
    ∀ i ∈ Finset.Icc 1 10, ∀ j ∈ Finset.Icc 1 10,
      i.factorial * j.factorial = 3628800 →
      (i, j) = (1, 10) ∨ (i, j) = (10, 1) ∨ (i, j) = (6, 7) ∨ (i, j) = (7, 6) := by
  decide

lemma factorial_strict_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    a.factorial < b.factorial := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases h : a = k
    · subst h
      rw [Nat.factorial_succ]
      have hpos : 0 < a.factorial := Nat.factorial_pos a
      nlinarith
    · have hlt : a < k := by omega
      have h1 : a.factorial < k.factorial := ih hlt
      rw [Nat.factorial_succ]
      have hpos : 0 < k.factorial := Nat.factorial_pos k
      nlinarith

lemma factorial_inj_ge_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (heq : a.factorial = b.factorial) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd heq (ne_of_lt (factorial_strict_mono ha h))
  · exact h
  · exact absurd heq.symm (ne_of_lt (factorial_strict_mono hb h))

lemma a_ten_fac : a (Nat.factorial 10) = 4 := by
  unfold a
  have h10 : Nat.factorial 10 = 3628800 := by decide
  have hset :
      ((Finset.Icc 1 (Nat.factorial 10) ×ˢ Finset.Icc 1 (Nat.factorial 10)).filter
        (fun p => p.1.factorial * p.2.factorial = Nat.factorial 10)) =
      ({(1, 10), (10, 1), (6, 7), (7, 6)} : Finset (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hi1, _⟩, ⟨hj1, _⟩⟩, hmul⟩
      have hi10 : i ≤ 10 := by
        by_contra hgt
        have h11 : Nat.factorial 11 ≤ i.factorial := Nat.factorial_le (by omega)
        have hpos : 1 ≤ j.factorial := Nat.factorial_pos j
        have h11v : Nat.factorial 11 = 39916800 := by decide
        nlinarith
      have hj10 : j ≤ 10 := by
        by_contra hgt
        have h11 : Nat.factorial 11 ≤ j.factorial := Nat.factorial_le (by omega)
        have hpos : 1 ≤ i.factorial := Nat.factorial_pos i
        have h11v : Nat.factorial 11 = 39916800 := by decide
        nlinarith
      rw [h10] at hmul
      exact table_10_fac i (Finset.mem_Icc.mpr ⟨hi1, hi10⟩) j (Finset.mem_Icc.mpr ⟨hj1, hj10⟩) hmul
    · rintro (h | h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
        rw [h10] <;> refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by decide⟩
  rw [hset]
  decide

lemma pair_order_of_eq {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : 1 ≤ i₁) (hj₁ : 1 ≤ j₁)
    (hi₂ : 1 ≤ i₂) (hj₂ : 1 ≤ j₂) (hlt : i₁ < i₂)
    (heq : i₁.factorial * j₁.factorial = i₂.factorial * j₂.factorial) : j₂ < j₁ := by
  by_contra hle
  push Not at hle
  have h1 : i₁.factorial < i₂.factorial := factorial_strict_mono hi₁ hlt
  have h2 : j₁.factorial ≤ j₂.factorial := Nat.factorial_le hle
  have hpos : 0 < j₁.factorial := Nat.factorial_pos j₁
  nlinarith

lemma sort_three_pairs {p₁ p₂ p₃ : ℕ × ℕ}
    (h12 : p₁.1 ≠ p₂.1) (h13 : p₁.1 ≠ p₃.1) (h23 : p₂.1 ≠ p₃.1) :
    ∃ q₁ q₂ q₃ : ℕ × ℕ, q₁.1 < q₂.1 ∧ q₂.1 < q₃.1 ∧
      ({q₁, q₂, q₃} : Set (ℕ × ℕ)) = {p₁, p₂, p₃} := by
  rcases lt_or_gt_of_ne h12 with h12' | h12'
  · rcases lt_or_gt_of_ne h23 with h23' | h23'
    · exact ⟨p₁, p₂, p₃, h12', h23', by ext x; simp⟩
    · rcases lt_or_gt_of_ne h13 with h13' | h13'
      · exact ⟨p₁, p₃, p₂, h13', h23', by ext x; simp [or_comm, or_left_comm]⟩
      · exact ⟨p₃, p₁, p₂, h13', h12', by ext x; simp [or_comm, or_left_comm]⟩
  · rcases lt_or_gt_of_ne h13 with h13' | h13'
    · exact ⟨p₂, p₁, p₃, h12', h13', by ext x; simp [or_comm, or_left_comm]⟩
    · rcases lt_or_gt_of_ne h23 with h23' | h23'
      · exact ⟨p₂, p₃, p₁, h23', h13', by ext x; simp [or_comm, or_left_comm]⟩
      · exact ⟨p₃, p₂, p₁, h23', h12', by ext x; simp [or_comm, or_left_comm]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108069.main := by
  intro h1 h2
  refine ⟨⟨Nat.factorial 10, a_ten_fac⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_contra hgt
  push Not at hgt
  set S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun p => p.1.factorial * p.2.factorial = n)
  set U := S.filter (fun p => p.1 ≤ p.2)
  have hSsub : S ⊆ U ∪ U.image Prod.swap := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_image]
    by_cases hle : p.1 ≤ p.2
    · left
      exact Finset.mem_filter.mpr ⟨hp, hle⟩
    · right
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hp.2⟩
  have hUcard : 3 ≤ U.card := by
    have h1' : S.card ≤ (U ∪ U.image Prod.swap).card := Finset.card_le_card hSsub
    have h2' : (U ∪ U.image Prod.swap).card ≤ U.card + (U.image Prod.swap).card :=
      Finset.card_union_le _ _
    have h3' : (U.image Prod.swap).card ≤ U.card := Finset.card_image_le
    have hS5 : 5 ≤ S.card := by exact hgt
    omega
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hne12, hne13, hne23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < U.card)
  have hfst_inj : ∀ {p q : ℕ × ℕ}, p ∈ U → q ∈ U → p.1 = q.1 → p = q := by
    intro p q hp hq hf
    simp only [U, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    have hmul : p.1.factorial * p.2.factorial = q.1.factorial * q.2.factorial :=
      hp.1.2.trans hq.1.2.symm
    rw [hf] at hmul
    have hfac : p.2.factorial = q.2.factorial :=
      Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos q.1) hmul
    have hsnd : p.2 = q.2 := factorial_inj_ge_one hp.1.1.2.1 hq.1.1.2.1 hfac
    exact Prod.ext hf hsnd
  have hf12 : p₁.1 ≠ p₂.1 := fun h => hne12 (hfst_inj hp₁ hp₂ h)
  have hf13 : p₁.1 ≠ p₃.1 := fun h => hne13 (hfst_inj hp₁ hp₃ h)
  have hf23 : p₂.1 ≠ p₃.1 := fun h => hne23 (hfst_inj hp₂ hp₃ h)
  obtain ⟨q₁, q₂, q₃, hq12, hq23, hseteq⟩ := sort_three_pairs hf12 hf13 hf23
  have hqmem : ∀ q, q ∈ ({q₁, q₂, q₃} : Set (ℕ × ℕ)) → q ∈ U := by
    intro q hq
    rw [hseteq] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hq₁ := hqmem q₁ (by simp)
  have hq₂ := hqmem q₂ (by simp)
  have hq₃ := hqmem q₃ (by simp)
  simp only [U, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq₁ hq₂ hq₃
  have heq12 : q₁.1.factorial * q₁.2.factorial = q₂.1.factorial * q₂.2.factorial :=
    hq₁.1.2.trans hq₂.1.2.symm
  have heq13 : q₁.1.factorial * q₁.2.factorial = q₃.1.factorial * q₃.2.factorial :=
    hq₁.1.2.trans hq₃.1.2.symm
  have heq23 : q₂.1.factorial * q₂.2.factorial = q₃.1.factorial * q₃.2.factorial :=
    hq₂.1.2.trans hq₃.1.2.symm
  have hj21 : q₂.2 < q₁.2 :=
    pair_order_of_eq hq₁.1.1.1.1 hq₁.1.1.2.1 hq₂.1.1.1.1 hq₂.1.1.2.1 hq12 heq12
  have hj32 : q₃.2 < q₂.2 :=
    pair_order_of_eq hq₂.1.1.1.1 hq₂.1.1.2.1 hq₃.1.1.1.1 hq₃.1.1.2.1 hq23 heq23
  by_cases h1eq : q₁.1 = 1
  · rw [h1eq, Nat.factorial_one, one_mul] at heq12 heq13
    exact h1 q₂.1 q₃.1 q₁.2 q₂.2 q₃.2 (by omega) hq23 hq₃.2 hj32 hj21 ⟨heq12, heq13⟩
  · exact h2 q₁.1 q₂.1 q₃.1 q₁.2 q₂.2 q₃.2 (by omega) hq12 hq23 hq₃.2 hj32 hj21 ⟨heq12, heq13⟩

end OMA.R_oeis_a108069_R1
