import OMAReductions.R_oeis_a337121_R1

-- Step oeis-a337121.R1.H1: hypothesis H1 of reduction oeis-a337121.R1
-- Credit: @TunaTuskW
-- H1 := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → 0 < a n

namespace OMA.Proof_oeis_a337121_R1_H1

open OMA.S_oeis_a337121

/-- Fast trial-division primality check valid for all `p < 576`. -/
def checkPrime24 (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 576) &&
    (List.range 22).all (fun k => decide (p ≤ k + 2 ∨ p % (k + 2) ≠ 0))

/-- Fast compositeness check using trial divisors `2..23`. -/
def notPrime24 (p : ℕ) : Bool :=
  decide (p < 2) ||
    (List.range 22).any (fun k => decide (k + 2 < p ∧ p % (k + 2) = 0))

lemma prime_of_checkPrime24 {p : ℕ} (h : checkPrime24 p = true) : p.Prime := by
  unfold checkPrime24 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp2, hplt⟩, hall⟩ := h
  by_contra hnp
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_ge2 : 2 ≤ p.minFac := hmf_prime.two_le
  have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt24 : p.minFac < 24 := by nlinarith
  have hmf_ltp : p.minFac < p := by nlinarith
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  have hspec := hall (p.minFac - 2) (by omega)
  have heq : p.minFac - 2 + 2 = p.minFac := by omega
  rw [heq] at hspec
  omega

lemma not_prime_of_notPrime24 {p : ℕ} (h : notPrime24 p = true) : ¬ p.Prime := by
  unfold notPrime24 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  intro hp
  rcases h with hlt2 | ⟨k, _, hlt, hmod⟩
  · have := hp.two_le; omega
  · have hdvd : k + 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd (k + 2) hdvd with h1 | hself <;> omega

lemma nextPrime_eq {p q : ℕ} (hpq : p < q) (hq : q < 2 * p + 2) (hqp : q.Prime)
    (hnone : ∀ r, p < r → r < q → ¬ r.Prime) : nextPrime p = q := by
  unfold nextPrime
  have hfind : (List.range (2 * p + 2)).find? (fun r => decide (p < r ∧ Nat.Prime r)) = some q := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp [hpq, hqp], List.range q, (List.range (2 * p + 2 - (q + 1))).map (· + (q + 1)), ?_, ?_⟩
    · have hlen : 2 * p + 2 = q + 1 + (2 * p + 2 - (q + 1)) := by omega
      conv_lhs => rw [hlen, List.range_add, List.range_succ, List.append_assoc]
      simp only [List.cons_append, List.nil_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and, List.map_inj_left, List.mem_range]
      intro a _
      omega
    · intro r hr
      rw [List.mem_range] at hr
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨hpr, hrp⟩
      exact hnone r hpr hr hrp
  rw [hfind]
  rfl

/-- First 100 primes (0-indexed: `primes100[k] = prime0 k`). -/
def primes100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

set_option maxRecDepth 100000 in
lemma primes100_step_ok :
    (List.range 99).all (fun k =>
      let p := primes100.getD k 0
      let q := primes100.getD (k + 1) 0
      decide (p < q) && decide (q < 2 * p + 2) && checkPrime24 q &&
      (List.range (q - p - 1)).all (fun j => notPrime24 (p + 1 + j))) = true := by
  decide

lemma prime0_eq_primes100 : ∀ k : ℕ, k < 100 → prime0 k = primes100.getD k 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk99 : k < 99 := by omega
    have hprev : prime0 k = primes100.getD k 0 := ih (by omega)
    have hrow := List.all_eq_true.mp primes100_step_ok k (List.mem_range.mpr hk99)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hrow
    obtain ⟨⟨⟨hpq, hq2p⟩, hqprime⟩, hgap⟩ := hrow
    rw [prime0, hprev]
    apply nextPrime_eq hpq hq2p (prime_of_checkPrime24 hqprime)
    intro r hpr hrq
    have hj : r - (primes100.getD k 0 + 1) < primes100.getD (k + 1) 0 - primes100.getD k 0 - 1 := by omega
    have heq : primes100.getD k 0 + 1 + (r - (primes100.getD k 0 + 1)) = r := by omega
    have hnp := hgap (r - (primes100.getD k 0 + 1)) hj
    rw [heq] at hnp
    exact not_prime_of_notPrime24 hnp

lemma M_pow2_mul {e m : ℕ} (hm : m = 1 ∨ (m.Prime ∧ m ≠ 2)) : M (2 ^ e * m) = m := by
  unfold M
  rcases hm with rfl | ⟨hmp, hm2⟩
  · rw [mul_one]
    have hempty : ((2 ^ e).primeFactors.filter (fun p => p ≠ 2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ 2 ^ e := Nat.dvd_of_mem_primeFactors hp
      have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hdvd
      have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2
      simp [heq]
    rw [hempty]
    simp
  · have hsing : ((2 ^ e * m).primeFactors.filter (fun p => p ≠ 2)) = {m} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hp2⟩
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ 2 ^ e * m := Nat.dvd_of_mem_primeFactors hp
        rcases hpp.dvd_mul.mp hdvd with h2e | hm_dvd
        · have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow h2e
          exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2) hp2
        · exact (Nat.prime_dvd_prime_iff_eq hpp hmp).mp hm_dvd
      · rintro rfl
        refine ⟨Nat.mem_primeFactors.mpr ⟨hmp, dvd_mul_left _ _, ?_⟩, hm2⟩
        exact mul_ne_zero (pow_ne_zero e (by decide)) hmp.ne_zero
    rw [hsing, Finset.sup_singleton, id_eq]
    have : 1 ≤ m := hmp.one_le
    omega

/-- Explicit witnesses `(p1, p2, mval, e)` for `n = 4..100` (indexed by `n - 4`). -/
def witnesses : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5, 3, 1, 1), (7, 5, 1, 1), (11, 3, 1, 3), (13, 5, 1, 3), (17, 5, 3, 2),
   (19, 7, 3, 2), (23, 7, 1, 4), (29, 5, 3, 3), (31, 11, 5, 2), (37, 5, 1, 5),
   (29, 17, 3, 2), (37, 13, 3, 3), (43, 11, 1, 5), (43, 19, 3, 3), (53, 13, 5, 3),
   (59, 11, 3, 4), (67, 11, 7, 3), (59, 19, 5, 3), (67, 23, 11, 2), (73, 17, 7, 3),
   (61, 29, 1, 5), (71, 31, 5, 3), (83, 19, 1, 6), (101, 5, 3, 5), (103, 7, 3, 5),
   (97, 17, 5, 4), (89, 37, 13, 2), (113, 17, 3, 5), (113, 37, 19, 2), (127, 23, 13, 3),
   (97, 53, 11, 2), (139, 11, 1, 7), (101, 53, 3, 4), (101, 61, 5, 3), (131, 43, 11, 3),
   (109, 61, 3, 4), (151, 23, 1, 7), (149, 37, 7, 4), (173, 13, 5, 5), (181, 29, 19, 3),
   (179, 19, 5, 5), (191, 43, 37, 2), (197, 5, 3, 6), (199, 23, 11, 4), (137, 89, 3, 4),
   (211, 19, 3, 6), (197, 37, 5, 5), (227, 19, 13, 4), (179, 67, 7, 4), (223, 59, 41, 2),
   (241, 17, 7, 5), (239, 31, 13, 4), (229, 37, 3, 6), (263, 7, 1, 8), (233, 41, 3, 6),
   (269, 37, 29, 3), (269, 13, 1, 8), (239, 47, 3, 6), (211, 83, 1, 7), (251, 59, 3, 6),
   (271, 47, 7, 5), (239, 79, 5, 5), (269, 61, 13, 4), (263, 71, 3, 6), (331, 11, 5, 6),
   (271, 79, 3, 6), (337, 17, 5, 6), (241, 113, 1, 7), (347, 79, 67, 2), (281, 89, 3, 6),
   (349, 29, 5, 6), (367, 83, 71, 2), (307, 83, 7, 5), (347, 103, 61, 2), (241, 173, 17, 2),
   (367, 71, 37, 3), (367, 47, 5, 6), (349, 101, 31, 3), (373, 53, 5, 6), (331, 107, 7, 5),
   (379, 59, 5, 6), (397, 113, 71, 2), (383, 79, 19, 4), (439, 23, 13, 5), (373, 101, 17, 4),
   (397, 101, 37, 3), (443, 67, 47, 3), (461, 13, 7, 6), (467, 19, 7, 6), (439, 71, 23, 4),
   (443, 127, 79, 2), (443, 59, 3, 7), (479, 31, 7, 6), (383, 127, 1, 8), (443, 151, 73, 2),
   (457, 89, 23, 4), (433, 113, 5, 6)]

set_option maxRecDepth 100000 in
lemma witnesses_ok :
    (List.range 97).all (fun idx =>
      let q := primes100.getD (idx + 3) 0
      let w := witnesses.getD idx (0, 0, 0, 0)
      let p1 := w.1
      let p2 := w.2.1
      let mv := w.2.2.1
      let e := w.2.2.2
      checkPrime24 p1 && checkPrime24 p2 &&
      decide (p1 ≠ 2) && decide (p2 ≠ 2) &&
      decide (p2 < p1) && decide (p1 < q) &&
      (decide (mv = 1) || (checkPrime24 mv && decide (mv ≠ 2))) &&
      decide (p1 - p2 = 2 ^ e * mv) &&
      decide (p2 < p1 + mv) &&
      decide (p1 + p2 = q + mv)) = true := by
  decide

end OMA.Proof_oeis_a337121_R1_H1

open OMA.S_oeis_a337121 OMA.Proof_oeis_a337121_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n hn4 hn100
  have hpr : pr n = primes100.getD (n - 1) 0 := prime0_eq_primes100 (n - 1) (by omega)
  have hidx : n - 4 < 97 := by omega
  have hrow := List.all_eq_true.mp witnesses_ok (n - 4) (List.mem_range.mpr hidx)
  have hidx3 : n - 4 + 3 = n - 1 := by omega
  rw [hidx3, ← hpr] at hrow
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hp1ne2⟩, hp2ne2⟩, hp2lt1⟩, hp1ltq⟩, hmv_ok⟩, hdiff⟩, hlt_sum⟩, heq_sum⟩ := hrow
  set w := witnesses.getD (n - 4) (0, 0, 0, 0)
  have hM : M (w.1 - w.2.1) = w.2.2.1 := by
    rw [hdiff]
    apply M_pow2_mul
    rcases hmv_ok with h1 | ⟨hmp, hmne2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨prime_of_checkPrime24 hmp, hmne2⟩
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(w.1, w.2.1), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨hp1ltq, lt_trans hp2lt1 hp1ltq⟩, prime_of_checkPrime24 hp1, prime_of_checkPrime24 hp2,
    hp1ne2, hp2ne2, hp2lt1, ?_, ?_⟩
  · rw [hM]; exact hlt_sum
  · rw [hM]; exact heq_sum
