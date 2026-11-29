import OMAStatements.S_oeis_a325116

-- Reduction oeis-a325116.R1 of A325116: Length of longest run of consecutive even integers having exactly n divisors.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A325116 (`IsGreatest (runLengths 24) 15`) via 2-adic upper bound and Dickson's conjecture

We prove the full upper bound `∀ k ∈ runLengths 24, k ≤ 15` directly: among any 16 consecutive
positive integers `m, m + 1, ..., m + 15`, some `m + i` satisfies `(m + i) % 16 = 8`, so
`2 * (m + i) = 16 * u` with `u` odd. By multiplicativity of the divisor count,
`(2 * (m + i)).divisors.card = 5 * u.divisors.card`, which cannot equal `24`.

The remaining existence claim `HasRun 24 15` is reduced to:
* `H1`: Dickson's conjecture for 15 admissible linear forms.
* `H2`: Existence of an explicit admissible 15-tuple of linear forms whose simultaneous primality
  yields 15 consecutive even integers each having 24 divisors.
-/

namespace OMA.R_oeis_a325116_R1

open OMA.S_oeis_a325116

/-- Dickson's conjecture for 15 admissible linear forms. -/
def H1 : Prop :=
  ∀ (a b : Fin 15 → ℕ), (∀ i, 0 < a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i : Fin 15, ¬ p ∣ (a i * t + b i)) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ ∀ i : Fin 15, (a i * t + b i).Prime

/-- Existence of an admissible 15-tuple of linear forms certifying a 15-run of 24-divisor evens. -/
def H2 : Prop :=
  ∃ (a b : Fin 15 → ℕ) (M r B : ℕ), 0 < M ∧ (∀ i, 0 < a i) ∧
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i : Fin 15, ¬ p ∣ (a i * t + b i)) ∧
    ∀ t : ℕ, B < t → (∀ i : Fin 15, (a i * t + b i).Prime) →
      ∀ i : Fin 15, (2 * (M * t + r + i.val)).divisors.card = 24

lemma divisors_card_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_zero_apply] using hm

lemma le_fifteen_of_mem {k : ℕ} (hk : k ∈ runLengths 24) : k ≤ 15 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨m, hm, hrun⟩ := hk
  set i := (24 - m % 16) % 16
  have hi : i < k := by omega
  have hmod : (m + i) % 16 = 8 := by omega
  set u := (m + i) / 8
  have hu_odd : u % 2 = 1 := by omega
  have heq : 2 * (m + i) = 16 * u := by omega
  have hcop : Nat.Coprime 16 u := by
    have h2u : Nat.Coprime 2 u := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have : Nat.Coprime (2 ^ 4) u := h2u.pow_left 4
    simpa using this
  have hcard : (2 * (m + i)).divisors.card = 24 := hrun i hi
  rw [heq, divisors_card_mul_of_coprime hcop] at hcard
  have h16 : (16 : ℕ).divisors.card = 5 := by decide
  rw [h16] at hcard
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a325116.main := by
  intro h1 h2
  refine ⟨?_, fun k hk => le_fifteen_of_mem hk⟩
  obtain ⟨a, b, M, r, B, hM, ha, hadm, hcert⟩ := h2
  obtain ⟨t, htB, hprime⟩ := h1 a b ha hadm B
  refine ⟨M * t + r, ?_, ?_⟩
  · nlinarith
  · intro i hi
    exact hcert t htB hprime ⟨i, hi⟩

end OMA.R_oeis_a325116_R1
