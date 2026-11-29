import OMAStatements.S_oeis_a175424

-- Reduction oeis-a175424.R1 of A175424: Iteration steps of left-associated decimal digit power towers to a single digit.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A175424 (`IsGreatest (Set.range a) 4`) to five base powers

We prove directly that:
* `a 33 = 4`, witnessed by `33 → 27 → 49 → 6561 → 1`, establishing `4 ∈ Set.range a`.
* For every `d : ℕ` and `ds : List ℕ`, `ds.foldl (· ^ ·) d = d ^ ds.prod`, so for any `n ≥ 10`
  with units digit `d = n % 10` and upper-digit product `P = (Nat.digits 10 (n / 10)).prod`,
  `step n = d ^ P`.
* Whenever `n < 10`, `d ≤ 1`, or `P = 0`, we have `a n ≤ 1 ≤ 4`.
* Otherwise `d ∈ {2, 3, 4, 5, 6, 7, 8, 9}` and `1 ≤ P`. Folding `4 = 2^2`, `8 = 2^3`, `9 = 3^2`
  into the exponent reduces `a n ≤ 4` for all `n : ℕ` to `a (b ^ P) ≤ 3` for `b ∈ {2, 3, 5, 6, 7}`:
  - `H1`: `b ∈ {2, 3}`.
  - `H2`: `b ∈ {5, 6, 7}`.
-/

namespace OMA.R_oeis_a175424_R1

open OMA.S_oeis_a175424

/-- Every positive power of `2` or `3` has persistence at most `3`. -/
def H1 : Prop := ∀ P : ℕ, 1 ≤ P → a (2 ^ P) ≤ 3 ∧ a (3 ^ P) ≤ 3

/-- Every positive power of `5`, `6`, or `7` has persistence at most `3`. -/
def H2 : Prop := ∀ P : ℕ, 1 ≤ P → a (5 ^ P) ≤ 3 ∧ a (6 ^ P) ≤ 3 ∧ a (7 ^ P) ≤ 3

lemma foldl_pow_eq (d : ℕ) (ds : List ℕ) : ds.foldl (· ^ ·) d = d ^ ds.prod := by
  induction ds generalizing d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.prod_cons, ih, ← pow_mul]

lemma step_33 : step 33 = 27 := by decide
lemma step_27 : step 27 = 49 := by decide
lemma step_49 : step 49 = 6561 := by decide
lemma step_6561 : step 6561 = 1 := by decide

lemma a_33 : a 33 = 4 := by
  have hex : ∃ k : ℕ, step^[k] 33 < 10 := by
    refine ⟨4, ?_⟩
    show step (step (step (step 33))) < 10
    rw [step_33, step_27, step_49, step_6561]
    norm_num
  unfold a
  rw [dif_pos hex]
  have hfind : Nat.find hex = 4 := by
    rw [Nat.find_eq_iff]
    refine ⟨?_, ?_⟩
    · show step (step (step (step 33))) < 10
      rw [step_33, step_27, step_49, step_6561]
      norm_num
    · intro m hm
      interval_cases m
      · show ¬ 33 < 10; norm_num
      · show ¬ step 33 < 10; rw [step_33]; norm_num
      · show ¬ step (step 33) < 10; rw [step_33, step_27]; norm_num
      · show ¬ step (step (step 33)) < 10; rw [step_33, step_27, step_49]; norm_num
  rw [hfind]
  rfl

lemma a_le_of_step_lt {n : ℕ} (h : step n < 10) : a n ≤ 4 := by
  have hex : ∃ k : ℕ, step^[k] n < 10 := ⟨1, by simpa using h⟩
  unfold a
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ 1 := Nat.find_min' hex (by simpa using h)
  omega

lemma a_le_add_one_step (n : ℕ) (h : a (step n) ≤ 3) : a n ≤ 4 := by
  by_cases hex : ∃ k : ℕ, step^[k] (step n) < 10
  · have hex' : ∃ k : ℕ, step^[k] n < 10 := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    unfold a at h ⊢
    rw [dif_pos hex] at h
    rw [dif_pos hex']
    have hle : Nat.find hex' ≤ Nat.find hex + 1 :=
      Nat.find_min' hex' (by rw [Function.iterate_succ_apply]; exact Nat.find_spec hex)
    omega
  · by_cases hlt : n < 10
    · have hex' : ∃ k : ℕ, step^[k] n < 10 := ⟨0, hlt⟩
      unfold a
      rw [dif_pos hex']
      have hle : Nat.find hex' ≤ 0 := Nat.find_min' hex' hlt
      omega
    · have hno : ¬ ∃ k : ℕ, step^[k] n < 10 := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => exact hlt hk
        | succ k' => exact hex ⟨k', by rwa [Function.iterate_succ_apply] at hk⟩
      unfold a
      rw [dif_neg hno]
      norm_num

lemma step_eq_pow (n : ℕ) (hn : 10 ≤ n) :
    step n = (n % 10) ^ (Nat.digits 10 (n / 10)).prod := by
  unfold step
  rw [Nat.digits_def' (by norm_num : 1 < 10) (by omega : 0 < n)]
  exact foldl_pow_eq (n % 10) (Nat.digits 10 (n / 10))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a175424.main := by
  intro h1 h2
  refine ⟨⟨33, a_33⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hlt : n < 10
  · have hex : ∃ k : ℕ, step^[k] n < 10 := ⟨0, hlt⟩
    unfold a
    rw [dif_pos hex]
    have hle : Nat.find hex ≤ 0 := Nat.find_min' hex hlt
    omega
  · have hn : 10 ≤ n := by omega
    have hstep := step_eq_pow n hn
    set d := n % 10
    set P := (Nat.digits 10 (n / 10)).prod
    by_cases hP0 : P = 0
    · apply a_le_of_step_lt
      rw [hstep, hP0, pow_zero]
      norm_num
    · have hP1 : 1 ≤ P := by omega
      have hd10 : d < 10 := Nat.mod_lt n (by norm_num)
      interval_cases d
      · apply a_le_of_step_lt
        rw [hstep, zero_pow (by omega)]
        norm_num
      · apply a_le_of_step_lt
        rw [hstep, one_pow]
        norm_num
      · apply a_le_add_one_step
        rw [hstep]
        exact (h1 P hP1).1
      · apply a_le_add_one_step
        rw [hstep]
        exact (h1 P hP1).2
      · apply a_le_add_one_step
        rw [hstep, show (4 : ℕ) ^ P = 2 ^ (2 * P) by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
        exact (h1 (2 * P) (by omega)).1
      · apply a_le_add_one_step
        rw [hstep]
        exact (h2 P hP1).1
      · apply a_le_add_one_step
        rw [hstep]
        exact (h2 P hP1).2.1
      · apply a_le_add_one_step
        rw [hstep]
        exact (h2 P hP1).2.2
      · apply a_le_add_one_step
        rw [hstep, show (8 : ℕ) ^ P = 2 ^ (3 * P) by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]]
        exact (h1 (3 * P) (by omega)).1
      · apply a_le_add_one_step
        rw [hstep, show (9 : ℕ) ^ P = 3 ^ (2 * P) by rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul]]
        exact (h1 (2 * P) (by omega)).2

end OMA.R_oeis_a175424_R1
