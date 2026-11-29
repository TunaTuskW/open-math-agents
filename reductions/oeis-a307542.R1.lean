import OMAStatements.S_oeis_a307542

-- Reduction oeis-a307542.R1 of A307542: Even integers k whose least Goldbach prime p satisfies k - p < p^2.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A307542 (`IsGreatest S 63274`)

We prove directly that:
* `63274 ∈ S`, with least Goldbach prime `p = 293` (`63274 - 293 = 62981` is prime, `62981 < 293^2`,
  and for each of the 61 primes `q < 293`, an explicit proper divisor witnesses that `63274 - q`
  is composite).
* For any even `k > 63274`, exhibiting any prime `q` with `(k - q).Prime` and `q^2 + q ≤ k`
  forces `k ∉ S` (since the least Goldbach prime `p` satisfies `p ≤ q`, hence `p^2 ≤ q^2 ≤ k - q ≤ k - p`).

Splitting even `k > 63274` by `k % 6` reduces the conjecture to three residue-class hypotheses:
* `H1`: `k ≡ 0 (mod 6)`.
* `H2`: `k ≡ 2 (mod 6)`.
* `H3`: `k ≡ 4 (mod 6)`.
-/

namespace OMA.R_oeis_a307542_R1

open OMA.S_oeis_a307542

/-- Even `k > 63274` with `k ≡ 0 (mod 6)` has a Goldbach prime `q` with `q^2 + q ≤ k`. -/
def H1 : Prop := ∀ k : ℕ, 63274 < k → k % 6 = 0 →
    ∃ q : ℕ, q.Prime ∧ (k - q).Prime ∧ q ^ 2 + q ≤ k

/-- Even `k > 63274` with `k ≡ 2 (mod 6)` has a Goldbach prime `q` with `q^2 + q ≤ k`. -/
def H2 : Prop := ∀ k : ℕ, 63274 < k → k % 6 = 2 →
    ∃ q : ℕ, q.Prime ∧ (k - q).Prime ∧ q ^ 2 + q ≤ k

/-- Even `k > 63274` with `k ≡ 4 (mod 6)` has a Goldbach prime `q` with `q^2 + q ≤ k`. -/
def H3 : Prop := ∀ k : ℕ, 63274 < k → k % 6 = 4 →
    ∃ q : ℕ, q.Prime ∧ (k - q).Prime ∧ q ^ 2 + q ≤ k

lemma not_prime_of_mod_eq_zero {m d : ℕ} (hd1 : 1 < d) (hdm : d < m) (h : m % d = 0) :
    ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega

lemma witness_63274_divisors :
    ∀ p ∈ ([(2, 2), (3, 13), (5, 151), (7, 3), (11, 41), (13, 3), (17, 17), (19, 3),
      (23, 19), (29, 5), (31, 3), (37, 3), (41, 37), (43, 3), (47, 23), (53, 191),
      (59, 5), (61, 3), (67, 3), (71, 7), (73, 3), (79, 3), (83, 29), (89, 5),
      (97, 3), (101, 11), (103, 3), (107, 13), (109, 3), (113, 7), (127, 3), (131, 233),
      (137, 19), (139, 3), (149, 5), (151, 3), (157, 3), (163, 3), (167, 11), (173, 89),
      (179, 5), (181, 3), (191, 199), (193, 3), (197, 7), (199, 3), (211, 3), (223, 3),
      (227, 67), (229, 3), (233, 11), (239, 5), (241, 3), (251, 19), (257, 29), (263, 13),
      (269, 5), (271, 3), (277, 3), (281, 7), (283, 3)] : List (ℕ × ℕ)),
      1 < p.2 ∧ p.2 < 63274 - p.1 ∧ (63274 - p.1) % p.2 = 0 := by
  decide

set_option maxRecDepth 20000 in
lemma primes_lt_293 :
    ∀ q ∈ Finset.range 293, q.Prime →
      ∃ p ∈ ([(2, 2), (3, 13), (5, 151), (7, 3), (11, 41), (13, 3), (17, 17), (19, 3),
        (23, 19), (29, 5), (31, 3), (37, 3), (41, 37), (43, 3), (47, 23), (53, 191),
        (59, 5), (61, 3), (67, 3), (71, 7), (73, 3), (79, 3), (83, 29), (89, 5),
        (97, 3), (101, 11), (103, 3), (107, 13), (109, 3), (113, 7), (127, 3), (131, 233),
        (137, 19), (139, 3), (149, 5), (151, 3), (157, 3), (163, 3), (167, 11), (173, 89),
        (179, 5), (181, 3), (191, 199), (193, 3), (197, 7), (199, 3), (211, 3), (223, 3),
        (227, 67), (229, 3), (233, 11), (239, 5), (241, 3), (251, 19), (257, 29), (263, 13),
        (269, 5), (271, 3), (277, 3), (281, 7), (283, 3)] : List (ℕ × ℕ)),
        p.1 = q := by
  decide

lemma mem_63274 : 63274 ∈ S := by
  refine ⟨⟨31637, by norm_num⟩, 293, ⟨⟨by norm_num, by norm_num⟩, ?_⟩, by norm_num⟩
  intro q hq
  by_contra hlt
  push Not at hlt
  obtain ⟨pair, hmem, hpeq⟩ := primes_lt_293 q (Finset.mem_range.mpr hlt) hq.1
  obtain ⟨hd1, hdm, hmod⟩ := witness_63274_divisors pair hmem
  rw [hpeq] at hdm hmod
  exact not_prime_of_mod_eq_zero hd1 hdm hmod hq.2

lemma not_mem_of_small_goldbach {k q : ℕ} (hq : q.Prime) (hkq : (k - q).Prime)
    (hle : q ^ 2 + q ≤ k) : k ∉ S := by
  rintro ⟨_, p, hp, hlt⟩
  have hpq : p ≤ q := hp.2 ⟨hq, hkq⟩
  have hsq : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hpq 2
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a307542.main := by
  intro h1 h2 h3
  refine ⟨mem_63274, ?_⟩
  intro k hk
  by_contra hgt
  push Not at hgt
  have hev : k % 2 = 0 := by
    obtain ⟨m, rfl⟩ := hk.1
    omega
  have hmod : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 4 := by omega
  rcases hmod with hm | hm | hm
  · obtain ⟨q, hq, hkq, hle⟩ := h1 k hgt hm
    exact not_mem_of_small_goldbach hq hkq hle hk
  · obtain ⟨q, hq, hkq, hle⟩ := h2 k hgt hm
    exact not_mem_of_small_goldbach hq hkq hle hk
  · obtain ⟨q, hq, hkq, hle⟩ := h3 k hgt hm
    exact not_mem_of_small_goldbach hq hkq hle hk

end OMA.R_oeis_a307542_R1
