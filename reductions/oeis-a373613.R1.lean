import OMAStatements.S_oeis_a373613

-- Reduction oeis-a373613.R1 of A373613: Positive integers that cannot be written as a sum of a practical number and a decagonal number.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A373613 (`S.Finite ∧ IsGreatest S 13613213`)

We prove directly that:
* Every power of two `2 ^ e` is practical (via `IsPractical 1` and `IsPractical x → IsPractical (2 * x)`),
  so no integer of the form `2 ^ e + k * (4 * k - 3)` belongs to `S`.
* An upper bound `∀ n ∈ S, n ≤ 13613213` automatically implies `S.Finite`.

This reduces the conjecture to:
* `H1`: the finite verification `13613213 ∈ S`.
* `H2`: every even `n > 13613213` not of the form `2 ^ e + k * (4 * k - 3)` lies outside `S`.
* `H3`: every odd `n > 13613213` not of the form `2 ^ e + k * (4 * k - 3)` lies outside `S`.
-/

namespace OMA.R_oeis_a373613_R1

open OMA.S_oeis_a373613

/-- Finite verification that `13613213` is not a practical number plus a decagonal number. -/
def H1 : Prop := 13613213 ∈ S

/-- Even integers `> 13613213` not of the form `2^e + k*(4k - 3)` lie outside `S`. -/
def H2 : Prop := ∀ n : ℕ, 13613213 < n → Even n →
    (∀ e k : ℕ, n ≠ 2 ^ e + k * (4 * k - 3)) → n ∉ S

/-- Odd integers `> 13613213` not of the form `2^e + k*(4k - 3)` lie outside `S`. -/
def H3 : Prop := ∀ n : ℕ, 13613213 < n → Odd n →
    (∀ e k : ℕ, n ≠ 2 ^ e + k * (4 * k - 3)) → n ∉ S

lemma isPractical_one : IsPractical 1 := by
  refine ⟨by norm_num, ?_⟩
  intro m hm
  have hm0 : m = 0 := by omega
  subst hm0
  exact ⟨∅, Finset.empty_subset _, by simp⟩

lemma isPractical_two_mul {x : ℕ} (hx : IsPractical x) : IsPractical (2 * x) := by
  refine ⟨by have := hx.1; omega, ?_⟩
  intro m hm
  have hsub_div : x.divisors ⊆ (2 * x).divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨dvd_mul_of_dvd_right hd.1 2, by have := hx.1; omega⟩
  by_cases hlt : m < x
  · obtain ⟨s, hs, hsum⟩ := hx.2 m hlt
    exact ⟨s, hs.trans hsub_div, hsum⟩
  · obtain ⟨s, hs, hsum⟩ := hx.2 (m - x) (by omega)
    have hnotmem : x ∉ s := by
      intro hmem
      have hle : x ≤ ∑ d ∈ s, d := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
      omega
    refine ⟨insert x s, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_insert] at hd
      rcases hd with rfl | hd
      · exact Nat.mem_divisors.mpr ⟨dvd_mul_left d 2, by have := hx.1; omega⟩
      · exact hsub_div (hs hd)
    · rw [Finset.sum_insert hnotmem, hsum]
      omega

lemma isPractical_two_pow (e : ℕ) : IsPractical (2 ^ e) := by
  induction e with
  | zero => simpa using isPractical_one
  | succ k ih =>
    rw [pow_succ']
    exact isPractical_two_mul ih

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a373613.main := by
  intro h1 h2 h3
  have hbound : ∀ n ∈ S, n ≤ 13613213 := by
    intro n hn
    by_contra hgt
    push Not at hgt
    have hnot_pow : ∀ e k : ℕ, n ≠ 2 ^ e + k * (4 * k - 3) := by
      intro e k heq
      exact hn.2 ⟨2 ^ e, k, isPractical_two_pow e, heq⟩
    rcases Nat.even_or_odd n with hev | hodd
    · exact h2 n hgt hev hnot_pow hn
    · exact h3 n hgt hodd hnot_pow hn
  refine ⟨(Set.finite_le_nat 13613213).subset hbound, ⟨h1, hbound⟩⟩

end OMA.R_oeis_a373613_R1
