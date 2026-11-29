import OMAStatements.S_oeis_a293142

-- Reduction oeis-a293142.R1 of A293142: Largest nonrepunit base-n circular prime (conjectured).
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A293142 to four base-specific upper bounds with digit restrictions

We prove directly that:
* `7 ∈ S 3`, `1013 ∈ S 4`, `3121 ∈ S 5`, and `211 ∈ S 6` (by kernel computation).
* For any base `n ≥ 2` and any circular prime `p > n`, every base-`n` digit `d ∈ Nat.digits n p`
  is coprime to `n`: both the units digit and leading digit of `p` are positive, so `Nat.digits n p`
  has at least two positive entries; rotating `d` to the units position therefore yields a prime
  `d + n * m > n`, ruling out any common prime factor `q` of `d` and `n`.
* Consequently:
  - in base `3`, every digit of `p > 7` lies in `{1, 2}` (`H1`);
  - in base `4`, every digit of `p > 1013` lies in `{1, 3}` (`H2`);
  - in base `5`, every digit of `p > 3121` is positive (`H3`);
  - in base `6`, every digit of `p > 211` lies in `{1, 5}` (`H4`).
-/

namespace OMA.R_oeis_a293142_R1

open OMA.S_oeis_a293142

/-- Base 3: no nonrepunit circular prime `p > 7` (all digits in `{1, 2}`). -/
def H1 : Prop := ∀ p ∈ S 3, 7 < p → (∀ d ∈ Nat.digits 3 p, d = 1 ∨ d = 2) → False

/-- Base 4: no nonrepunit circular prime `p > 1013` (all digits in `{1, 3}`). -/
def H2 : Prop := ∀ p ∈ S 4, 1013 < p → (∀ d ∈ Nat.digits 4 p, d = 1 ∨ d = 3) → False

/-- Base 5: no nonrepunit circular prime `p > 3121` (all digits positive). -/
def H3 : Prop := ∀ p ∈ S 5, 3121 < p → (∀ d ∈ Nat.digits 5 p, 0 < d) → False

/-- Base 6: no nonrepunit circular prime `p > 211` (all digits in `{1, 5}`). -/
def H4 : Prop := ∀ p ∈ S 6, 211 < p → (∀ d ∈ Nat.digits 6 p, d = 1 ∨ d = 5) → False

lemma mem_S3_7 : 7 ∈ S 3 := by
  refine ⟨by norm_num, ?_, by decide⟩
  intro i hi
  have hl : (Nat.digits 3 7).length = 2 := by decide
  rw [hl] at hi
  interval_cases i <;> decide

lemma mem_S4_1013 : 1013 ∈ S 4 := by
  have hd : Nat.digits 4 1013 = [1, 1, 3, 3, 3] := by decide
  refine ⟨by norm_num, ?_, by rw [hd]; decide⟩
  intro i hi
  rw [hd] at hi ⊢
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> norm_num [List.rotate, Nat.ofDigits]

lemma mem_S5_3121 : 3121 ∈ S 5 := by
  have hd : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by decide
  refine ⟨by norm_num, ?_, by rw [hd]; decide⟩
  intro i hi
  rw [hd] at hi ⊢
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> norm_num [List.rotate, Nat.ofDigits]

lemma mem_S6_211 : 211 ∈ S 6 := by
  have hd : Nat.digits 6 211 = [1, 5, 5] := by decide
  refine ⟨by norm_num, ?_, by rw [hd]; decide⟩
  intro i hi
  rw [hd] at hi ⊢
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> norm_num [List.rotate, Nat.ofDigits]

lemma countP_pos_le_sum (l : List ℕ) : l.countP (fun x => decide (0 < x)) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, List.sum_cons]
    by_cases ha : 0 < a
    · simp only [ha, decide_true, ↓reduceIte]; omega
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

lemma sum_le_ofDigits {n : ℕ} (hn : 1 ≤ n) (l : List ℕ) : l.sum ≤ Nat.ofDigits n l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, Nat.ofDigits_cons]
    have : t.sum ≤ n * Nat.ofDigits n t := le_trans ih (Nat.le_mul_of_pos_left _ (by omega))
    omega

lemma list_countP_ge_two {l : List ℕ} (hlen : 2 ≤ l.length)
    (h0 : 0 < l.headD 0) (hlast : ∀ h : l ≠ [], 0 < l.getLast h) :
    2 ≤ l.countP (fun x => decide (0 < x)) := by
  cases l with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.headD_cons] at h0
      have hl : 0 < (b :: u).getLast (List.cons_ne_nil b u) := by
        simpa using hlast (List.cons_ne_nil a (b :: u))
      rw [List.countP_cons]
      simp only [h0, decide_true, ↓reduceIte]
      have hmem : (b :: u).getLast (List.cons_ne_nil b u) ∈ b :: u :=
        List.getLast_mem (List.cons_ne_nil b u)
      have hge1 : 1 ≤ (b :: u).countP (fun x => decide (0 < x)) := by
        rw [Nat.one_le_iff_ne_zero, ne_eq, List.countP_eq_zero]
        push Not
        exact ⟨_, hmem, by simpa using hl⟩
      omega

lemma digits_countP_ge_two {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hgt : n < p) :
    2 ≤ (Nat.digits n p).countP (fun x => decide (0 < x)) := by
  apply list_countP_ge_two
  · by_contra hlt
    have hne : Nat.digits n p ≠ [] := by
      rw [Nat.digits_ne_nil_iff_ne_zero]; omega
    have hl1 : (Nat.digits n p).length = 1 := by
      have := List.length_pos_of_ne_nil hne; omega
    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hl1
    have hdp : p = d := by
      have := Nat.ofDigits_digits n p
      rw [hd] at this; simpa using this.symm
    have hdlt : d < n := Nat.digits_lt_base (by omega) (by rw [hd]; simp)
    omega
  · rw [Nat.digits_def' (by omega) (by omega), List.headD_cons]
    by_contra h0
    have hdvd : n ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd n hdvd with h | h <;> omega
  · intro hne
    have := Nat.getLast_digit_ne_zero n (show p ≠ 0 by omega)
    omega

lemma rotate_cons_of_lt {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    ∃ t : List α, l.rotate i = l[i] :: t := by
  have hne : l.rotate i ≠ [] := by
    intro h
    have h0 : l.length = 0 := by simpa [List.length_rotate] using congrArg List.length h
    omega
  cases hr : l.rotate i with
  | nil => exact absurd hr hne
  | cons a t =>
    refine ⟨t, ?_⟩
    have h0 : (l.rotate i)[0]'(by rw [List.length_rotate]; omega) = a := by
      simp [hr]
    have hrot : (l.rotate i)[0]'(by rw [List.length_rotate]; omega) = l[i] := by
      rw [List.getElem_rotate]
      simp [Nat.mod_eq_of_lt hi]
    rw [← h0, hrot]

lemma digit_not_dvd_of_circPrime {n p q : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hgt : n < p)
    (hcirc : IsCircPrime n p) (hq : q.Prime) (hqn : q ∣ n) :
    ∀ d ∈ Nat.digits n p, ¬ q ∣ d := by
  intro d hd hqd
  set l := Nat.digits n p
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨t, ht⟩ := rotate_cons_of_lt l hi
  have hpr : (Nat.ofDigits n (l.rotate i)).Prime := hcirc i hi
  rw [ht, Nat.ofDigits_cons] at hpr
  have hqdiv : q ∣ l[i] + n * Nat.ofDigits n t :=
    dvd_add hqd (dvd_mul_of_dvd_left hqn _)
  have heq : l[i] + n * Nat.ofDigits n t = q := by
    rcases hpr.eq_one_or_self_of_dvd q hqdiv with h | h
    · exact absurd h (ne_of_gt hq.one_lt)
    · exact h.symm
  have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqn
  have hcnt2 : 2 ≤ l.countP (fun x => decide (0 < x)) := digits_countP_ge_two hn hp hgt
  have hperm : (l.rotate i).countP (fun x => decide (0 < x)) =
      l.countP (fun x => decide (0 < x)) :=
    (List.rotate_perm l i).countP_eq _
  rw [ht, List.countP_cons] at hperm
  have ht_le : t.countP (fun x => decide (0 < x)) ≤ Nat.ofDigits n t :=
    le_trans (countP_pos_le_sum t) (sum_le_ofDigits (by omega) t)
  by_cases hdi : 0 < l[i]
  · simp only [hdi, decide_true, ↓reduceIte] at hperm
    have h1le : 1 ≤ Nat.ofDigits n t := by omega
    nlinarith
  · simp only [hdi, decide_false, Bool.false_eq_true, ↓reduceIte] at hperm
    have h2le : 2 ≤ Nat.ofDigits n t := by omega
    nlinarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a293142.main := by
  intro h1 h2 h3 h4
  refine ⟨⟨mem_S3_7, ?_⟩, ⟨mem_S4_1013, ?_⟩, ⟨mem_S5_3121, ?_⟩, ⟨mem_S6_211, ?_⟩⟩
  · intro p hp
    by_contra hgt
    push Not at hgt
    refine h1 p hp hgt ?_
    intro d hd
    have hlt : d < 3 := Nat.digits_lt_base (by norm_num) hd
    have hnd3 := digit_not_dvd_of_circPrime (by norm_num) hp.1 (by omega) hp.2.1
      Nat.prime_three (dvd_refl 3) d hd
    omega
  · intro p hp
    by_contra hgt
    push Not at hgt
    refine h2 p hp hgt ?_
    intro d hd
    have hlt : d < 4 := Nat.digits_lt_base (by norm_num) hd
    have hnd2 := digit_not_dvd_of_circPrime (by norm_num) hp.1 (by omega) hp.2.1
      Nat.prime_two (by norm_num) d hd
    omega
  · intro p hp
    by_contra hgt
    push Not at hgt
    refine h3 p hp hgt ?_
    intro d hd
    have hlt : d < 5 := Nat.digits_lt_base (by norm_num) hd
    have hnd5 := digit_not_dvd_of_circPrime (by norm_num) hp.1 (by omega) hp.2.1
      Nat.prime_five (dvd_refl 5) d hd
    omega
  · intro p hp
    by_contra hgt
    push Not at hgt
    refine h4 p hp hgt ?_
    intro d hd
    have hlt : d < 6 := Nat.digits_lt_base (by norm_num) hd
    have hnd2 := digit_not_dvd_of_circPrime (by norm_num) hp.1 (by omega) hp.2.1
      Nat.prime_two (by norm_num) d hd
    have hnd3 := digit_not_dvd_of_circPrime (by norm_num) hp.1 (by omega) hp.2.1
      Nat.prime_three (by norm_num) d hd
    omega

end OMA.R_oeis_a293142_R1
