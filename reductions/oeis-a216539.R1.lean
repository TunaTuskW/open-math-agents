import OMAStatements.S_oeis_a216539

-- Reduction oeis-a216539.R1 of A216539: Largest prime p such that there is no n-term arithmetic progression of primes ending with p.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A216539 (`IsGreatest (NoAPPrimes 3) 37`)

We prove directly that:
* `37 ∈ NoAPPrimes 3` (since `37` is prime and no `1 ≤ d ≤ 18` makes both `37 - d` and `37 - 2d`
  prime).
* Every prime `p` with `37 < p ≤ 200` belongs to a 3-term arithmetic progression of primes ending
  at `p` (`HasAP 3 p`), checked via `decide`.
* Every prime `p > 200` satisfies `p % 6 = 1` or `p % 6 = 5`, splitting the remaining primes into
  `H1` (`p ≡ 1 (mod 6)`) and `H2` (`p ≡ 5 (mod 6)`).
-/

namespace OMA.R_oeis_a216539_R1

open OMA.S_oeis_a216539

/-- Every prime `p > 200` with `p ≡ 1 (mod 6)` ends a 3-term arithmetic progression of primes. -/
def H1 : Prop := ∀ p : ℕ, 200 < p → p.Prime → p % 6 = 1 → HasAP 3 p

/-- Every prime `p > 200` with `p ≡ 5 (mod 6)` ends a 3-term arithmetic progression of primes. -/
def H2 : Prop := ∀ p : ℕ, 200 < p → p.Prime → p % 6 = 5 → HasAP 3 p

lemma no_ap_37_table :
    ∀ d ∈ Finset.Icc 1 18, ¬ ((37 - d).Prime ∧ (37 - 2 * d).Prime) := by
  decide

lemma mem_37 : 37 ∈ NoAPPrimes 3 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd0, hap⟩
  have h1 : (37 - d).Prime := by simpa using hap 1 (by norm_num)
  have h2 : (37 - 2 * d).Prime := by simpa [mul_comm] using hap 2 (by norm_num)
  have hd18 : d ≤ 18 := by
    have := h2.two_le
    omega
  exact no_ap_37_table d (Finset.mem_Icc.mpr ⟨hd0, hd18⟩) ⟨h1, h2⟩

set_option maxRecDepth 20000 in
lemma small_primes_table :
    ∀ p ∈ Finset.Icc 38 200, p.Prime →
      ∃ d ∈ Finset.Icc 1 (p / 2), (p - d).Prime ∧ (p - 2 * d).Prime := by
  decide

lemma hasAP_of_pair {p d : ℕ} (hp : p.Prime) (hd0 : 0 < d)
    (h1 : (p - d).Prime) (h2 : (p - 2 * d).Prime) : HasAP 3 p := by
  refine ⟨d, hd0, ?_⟩
  intro i hi
  interval_cases i
  · simpa using hp
  · simpa using h1
  · simpa [mul_comm] using h2

lemma prime_mod_six {p : ℕ} (hp : p.Prime) (hgt : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216539.main := by
  intro h1 h2
  refine ⟨mem_37, ?_⟩
  intro p hp
  by_contra hgt
  push Not at hgt
  by_cases hle : p ≤ 200
  · obtain ⟨d, hdmem, hd1, hd2⟩ :=
      small_primes_table p (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hp.1
    exact hp.2 (hasAP_of_pair hp.1 (Finset.mem_Icc.mp hdmem).1 hd1 hd2)
  · rcases prime_mod_six hp.1 (by omega) with hm | hm
    · exact hp.2 (h1 p (by omega) hp.1 hm)
    · exact hp.2 (h2 p (by omega) hp.1 hm)

end OMA.R_oeis_a216539_R1
