import NTT.ApproximateCore
import NTT.Basic
import NTT.Resultant

/-! Average over the admissible primes. The zero frequency contributes at most one
additional zero per prime. All the remaining zeros are counted with multiplicity
in the integer resultant by the prime-power divisibility theorem. -/

namespace NTT

open Polynomial
open scoped BigOperators

noncomputable section

private def badFrequencies {q : ℕ} (p : ℕ) (γ : ZMod p) (c : Fin q → ℤ) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun t => t.val ≠ 0 ∧ evalVec γ (fun i => (c i : ZMod p)) t = 0

private theorem badFrequencies_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ p - 1) (γ : ZMod p) (hγ : IsPrimitiveRoot γ q) (c : Fin q → ℤ) :
    p ^ (badFrequencies p γ c).card ∣
      ((cyclotomic q ℤ).resultant (coeffPolynomial c) q.totient (coeffPolynomial c).natDegree).natAbs := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  have H := pow_card_dvd_resultant q p hd (coeffPolynomial c)
  apply Int.natCast_dvd.mp
  rw [Nat.cast_pow]
  apply dvd_trans _ H
  apply pow_dvd_pow
  apply Finset.card_le_card_of_injOn (fun t : Fin q => γ ^ t.val)
  · intro t ht
    obtain ⟨ht0, htv⟩ := (Finset.mem_filter.mp ht).2
    have Hpow := (primitivePowers_injective hγ)
    have hne : γ ^ t.val ≠ 1 := by
      intro he
      have hh : γ ^ t.val = γ ^ (0 : Fin q).val := by simpa using he
      exact ht0 (congrArg Fin.val (Hpow hh))
    apply Finset.mem_filter.mpr
    refine ⟨mem_primitiveRoots_of_mem_nthRootsFinset hq ?_ hne, ?_⟩
    · apply (Polynomial.mem_nthRootsFinset hq.pos 1).2
      rw [← pow_mul, Nat.mul_comm, pow_mul, hγ.pow_eq_one, one_pow]
    · rw [← Polynomial.eval_map, eval_coeffPolynomial]
      simpa only [evalVec, pow_mul] using htv
  · exact (primitivePowers_injective hγ).injOn

private theorem card_eval_add_bad {q : ℕ} (hq : 0 < q) (p : ℕ) (γ : ZMod p)
    (c : Fin q → ℤ) :
    q ≤ (support (evalVec γ (fun i => (c i : ZMod p)))).card +
      (badFrequencies p γ c).card + 1 := by
  classical
  let v := evalVec γ (fun i => (c i : ZMod p))
  let Z := Finset.univ.filter (fun t : Fin q => v t = 0)
  have hc : Z.card + (support v).card = q := by
    simpa [Z, support] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) fun t : Fin q => v t = 0)
  let t0 : Fin q := ⟨0,hq⟩
  have hsub : Z ⊆ insert t0 (badFrequencies p γ c) := by
    intro t ht
    by_cases h : t.val = 0
    · exact Finset.mem_insert.mpr (.inl (Fin.ext h))
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp ht).2⟩))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  change q ≤ (support v).card + _ + 1
  omega

private theorem average_bound_arithmetic (q W P R S : ℝ) (hq : 1 < q)
    (hcount : q^3 ≤ P * (32 * Real.log q)) (hR : 0 ≤ R)
    (hlog : R * Real.log q ≤ (q - 1) * Real.log W)
    (hpt : P*q ≤ S+R+P) :
    q - 1 - 32*(q-1)*Real.log W/q^3 ≤ S/P := by
  have hq0 : 0 < q := by linarith
  have hpow : 0 < q^3 := by positivity
  have hL := Real.log_pos hq
  have hP : 0 < P := by
    by_contra! h
    exact (not_le_of_gt hpow) (hcount.trans (mul_nonpos_of_nonpos_of_nonneg h (by positivity)))
  have hrs : R*q^3 ≤ 32*(q-1)*Real.log W*P := calc
    _ ≤ R*(P*(32*Real.log q)) := mul_le_mul_of_nonneg_left hcount hR
    _ = (R*Real.log q)*(32*P) := by ring
    _ ≤ ((q-1)*Real.log W)*(32*P) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by ring
  have herr : R ≤ (32*(q-1)*Real.log W/q^3)*P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow]
    exact hrs
  apply (le_div_iff₀ hP).mpr
  linarith only [hpt,herr]

/-- Approximate Uncertainty, with expectation written as its finite arithmetic mean.
The generator may be chosen independently for each admissible prime. -/
theorem approximate_uncertainty {q : ℕ} (hq : q.Prime) (hm : ManyPrimes q)
    (c : Fin q → ℤ) (hc : c ≠ 0) (hs : (support c).card < q) (W : ℝ)
    (_hw : 2 ≤ W) (hl : (∑ i, |(c i : ℝ)|) ≤ W)
    (γ : (p : ℕ) → ZMod p) (hγ : ∀ p ∈ admissiblePrimes q, IsPrimitiveRoot (γ p) q) :
    (q : ℝ) - 1 - 32 * ((q : ℝ) - 1) * Real.log W / (q : ℝ)^3 ≤
      (∑ p ∈ admissiblePrimes q,
        ((support (evalVec (γ p) (fun i => (c i : ZMod p)))).card : ℝ)) /
        (admissiblePrimes q).card := by
  classical
  let P := admissiblePrimes q
  let r := fun p => (badFrequencies p (γ p) c).card
  let s := fun p => (support (evalVec (γ p) (fun i => (c i : ZMod p)))).card
  let N := ((cyclotomic q ℤ).resultant (coeffPolynomial c) q.totient
    (coeffPolynomial c).natDegree).natAbs
  have hz : ∃ i, c i = 0 := by
    by_contra! h
    have : support c = Finset.univ := Finset.eq_univ_of_forall (fun i => (mem_support c i).mpr (h i))
    simp [this] at hs
  obtain ⟨hN, hsize⟩ := cyclotomic_resultant_bounds hq (coeffPolynomial c) W
    (fun z hz' => coeffPolynomial_ne_at_primitive hq c hc hz hz')
    (fun z hz' => (coeffPolynomial_norm_at_primitive hq c hz').trans hl)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ q ∣ p - 1 :=
    (Finset.mem_filter.mp h).2
  have Hd : (∏ p ∈ P, p ^ r p) ∣ N := by
    refine Finset.prod_dvd_of_isRelPrime (fun a ha b hb hab => ?_) (fun p h => ?_)
    · exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _ (hp a ha).1 (hp b hb).1 hab)
    · exact badFrequencies_dvd (hp p h).1 hq (hp p h).2 (γ p) (hγ p h) c
  have Hpow : q ^ (∑ p ∈ P, r p) ≤ N := by
    calc
      _ = ∏ p ∈ P, q ^ r p := (Finset.prod_pow_eq_pow_sum P r q).symm
      _ ≤ ∏ p ∈ P, p ^ r p := by
        apply Finset.prod_le_prod'
        intro p h
        have hpp := (hp p h).1.one_lt
        have hqp := Nat.le_of_dvd (show 0 < p - 1 by omega) (hp p h).2
        exact Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.le_of_dvd (Int.natAbs_pos.mpr hN) Hd
  have Hreal : (q : ℝ) ^ (∑ p ∈ P, r p) ≤ (N : ℝ) := by exact_mod_cast Hpow
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hq0 : (0 : ℝ) < q := by linarith
  have Hlog := Real.log_le_log (pow_pos hq0 _) (Hreal.trans hsize)
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub hq.one_le, Nat.cast_one, Nat.cast_sum] at Hlog
  have hcount : (q : ℝ)^3 ≤ (P.card : ℝ) * (32 * Real.log q) :=
    (div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos hq1))).mp hm
  have hpt : (∑ p ∈ P, (q : ℝ)) ≤ ∑ p ∈ P, ((s p : ℝ) + (r p : ℝ) + 1) := by
    apply Finset.sum_le_sum
    intro p _
    exact_mod_cast card_eval_add_bad hq.pos p (γ p) c
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, mul_one] at hpt
  change _ ≤ (∑ p ∈ P, (s p : ℝ)) / P.card
  exact average_bound_arithmetic _ _ _ _ _ hq1 hcount
    (Finset.sum_nonneg fun p _ => Nat.cast_nonneg (r p)) Hlog hpt

end
end NTT
