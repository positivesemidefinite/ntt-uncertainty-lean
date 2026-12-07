import NTT.ApproximateCore
import NTT.Parseval
import NTT.Resultant
import NTT.Basic

/-! The fixed-prime estimates in the Weak Descartes theorem.  The integer
vector stores the chosen lifts, with zero at the unused exponents. -/
namespace NTT

open Polynomial

noncomputable section

/-- Count distinct roots among all q-th roots of unity modulo p. -/
def subgroupRootCount (p q : ℕ) [Fact p.Prime] (c : Fin q → ℤ) : ℕ :=
  ((nthRootsFinset q (1 : ZMod p)).filter
    (fun z => (coeffPolynomial c).eval₂ (Int.castRingHom _) z = 0)).card

private theorem log_product_le_of_energy {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    {B : ℝ} (hB : 0 < B) (hv : ∀ i ∈ s, 0 < v i)
    (he : ∑ i ∈ s, v i ^ 2 ≤ s.card * B) :
    2 * Real.log (∏ i ∈ s, v i) ≤ s.card * Real.log B := by
  classical
  have H := Finset.sum_le_sum (s := s) (f := fun i => Real.log (v i ^ 2 / B))
    (g := fun i => v i ^ 2 / B - 1) (fun i hi =>
      Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (hv i hi)) hB))
  have hd (i) (hi : i ∈ s) :
      Real.log (v i ^ 2 / B) = 2 * Real.log (v i) - Real.log B := by
    rw [Real.log_div (pow_ne_zero _ (hv i hi).ne') hB.ne', Real.log_pow]; norm_num
  rw [Finset.sum_congr rfl hd, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div] at H
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at H
  rw [Real.log_prod (fun i hi => (hv i hi).ne')]
  linarith [(div_le_iff₀ hB).2 he]

private theorem norm_sq_sum_pos {q : ℕ} (c : Fin q → ℤ) (hc : c ≠ 0) :
    0 < ∑ i, (c i : ℝ) ^ 2 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
    sq_pos_of_ne_zero (by exact_mod_cast hi)⟩

private theorem weak_root_estimates {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hpq : q ∣ p - 1) (c : Fin q → ℤ) (hc : c ≠ 0) (hs : ∃ i, c i = 0) :
    ∃ r : ℕ, subgroupRootCount p q c ≤ r + 1 ∧
      2 * (r : ℝ) * Real.log p ≤ (q - 1 : ℝ) *
        Real.log ((q : ℝ) / (q - 1) * ∑ i, (c i : ℝ) ^ 2) := by
  classical
  let F := coeffPolynomial c
  let s := primitiveRoots q ℂ
  let v (z : ℂ) := ‖(F.map (Int.castRingHom ℂ)).eval z‖
  let B := (q : ℝ) / (q - 1) * ∑ i, (c i : ℝ) ^ 2
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have hB : 0 < B := mul_pos (div_pos (by linarith) (by linarith)) (norm_sq_sum_pos c hc)
  have hcq : (s.card : ℝ) = q - 1 := by
    simp [s, Complex.card_primitiveRoots, Nat.totient_prime hq.out, Nat.cast_sub hq.out.one_le]
  have hv : ∀ z ∈ s, 0 < v z := fun z hz => norm_pos_iff.mpr <|
    coeffPolynomial_ne_at_primitive hq.out c hc hs (isPrimitiveRoot_of_mem_primitiveRoots hz)
  have he : ∑ z ∈ s, v z ^ 2 ≤ s.card * B := by
    rw [hcq]
    convert primitive_root_energy_le hq.out c using 1
    · simp [v, F, s, eval_coeffPolynomial]
    · dsimp [B]
      field_simp [ne_of_gt (sub_pos.mpr hq1)]
  have hprod := log_product_le_of_energy s v hB hv he
  rw [hcq] at hprod
  let Z := (cyclotomic q ℤ).resultant F q.totient F.natDegree
  have H := congrArg norm (cyclotomic_resultant_product hq.out.ne_zero F)
  have hnorm : (Z.natAbs : ℝ) = ∏ z ∈ s, v z := by
    simpa [Z, v, s, norm_prod, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs] using H
  have hZ : 0 < Z.natAbs := by
    have := Finset.prod_pos hv
    rw [← hnorm] at this
    exact_mod_cast this
  let t := (primitiveRoots q (ZMod p)).filter
    (fun z => F.eval₂ (Int.castRingHom _) z = 0)
  have hdiv : (p : ℤ) ^ t.card ∣ Z := pow_card_dvd_resultant q p hpq F
  have hlN : p ^ t.card ≤ Z.natAbs := Nat.le_of_dvd hZ (by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv)
  have hlR : (p : ℝ) ^ t.card ≤ (Z.natAbs : ℝ) := by exact_mod_cast hlN
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hlog := Real.log_le_log (pow_pos hp0 t.card) hlR
  rw [Real.log_pow, hnorm] at hlog
  refine ⟨t.card, ?_, by change _ ≤ _ * Real.log B; linarith⟩
  unfold subgroupRootCount
  rw [nthRootsFinset_eq_of_prime hq.out, Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_filter_le _ _).trans (by simp)) _)

/-- Weak Descartes: root count for an arbitrary integral lift of the sparse
coefficient vector. This first estimate also holds for q = 2. -/
theorem weakDescartes {q p : ℕ} [Fact q.Prime] [hp : Fact p.Prime]
    (hpq : q ∣ p - 1) (c : Fin q → ℤ) (hc : c ≠ 0) (hs : ∃ i, c i = 0) :
    (subgroupRootCount p q c : ℝ) ≤ 1 + (q - 1 : ℝ) / (2 * Real.log p) *
      Real.log ((q : ℝ) / (q - 1) * ∑ i, (c i : ℝ) ^ 2) := by
  obtain ⟨r, hr, h⟩ := weak_root_estimates hpq c hc hs
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpr : 0 < 2 * Real.log p := by positivity [Real.log_pos hp1]
  have hr' : (r : ℝ) ≤ (q - 1 : ℝ) / (2 * Real.log p) *
      Real.log ((q : ℝ) / (q - 1) * ∑ i, (c i : ℝ) ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpr]
    linarith
  have hr'' : (subgroupRootCount p q c : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hr
  linarith

/-- Under the strict height condition the possible additional root at 1
still leaves at most (q−1)/2 subgroup roots. -/
theorem weakDescartes_half {q p k : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hodd : Odd q) (hpq : q ∣ p - 1) (c : Fin q → ℤ) (hc : c ≠ 0)
    (hs : ∃ i, c i = 0) (hk : (support c).card ≤ k) (w : ℝ)
    (hw : ∀ i, |(c i : ℝ)| ≤ w) (hsmall : (q : ℝ) * k * w ^ 2 < (q - 1) * p) :
    subgroupRootCount p q c ≤ (q - 1) / 2 := by
  classical
  obtain ⟨r, hr, h⟩ := weak_root_estimates hpq c hc hs
  have hh : ∑ i, (c i : ℝ) ^ 2 ≤ (k : ℝ) * w ^ 2 := calc
    _ = ∑ i ∈ support c, (c i : ℝ) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [mem_support, not_not] at hi
      simp [hi]
    _ ≤ ∑ _i ∈ support c, w ^ 2 := Finset.sum_le_sum fun i _ =>
      by rw [← sq_abs (c i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_right (show ((support c).card : ℝ) ≤ k by exact_mod_cast hk)
        (sq_nonneg w)
  have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpos := norm_sq_sum_pos c hc
  have hB : 0 < (q : ℝ) / (q - 1) * ∑ i, (c i : ℝ)^2 :=
    mul_pos (div_pos (by linarith) (by linarith)) hpos
  have hcmp : (q : ℝ) / (q - 1) * ∑ i, (c i : ℝ)^2 < p := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (q : ℝ) by positivity)]
  have hlt := h.trans_lt (mul_lt_mul_of_pos_left (Real.log_lt_log hB hcmp) (by linarith))
  have hdouble : 2 * (r : ℝ) < q - 1 :=
    (mul_lt_mul_iff_left₀ (Real.log_pos hp1)).mp hlt
  have hn : 2 * r < q - 1 := by
    exact_mod_cast (show 2 * (r : ℝ) < ((q - 1 : ℕ) : ℝ) by
      simpa [Nat.cast_sub hq.out.one_le] using hdouble)
  obtain ⟨m, hm⟩ := hodd
  omega

end
end NTT
