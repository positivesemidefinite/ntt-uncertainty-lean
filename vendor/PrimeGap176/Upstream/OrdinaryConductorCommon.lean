/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.OrdinaryConductorSplit
import PrimeGap176.Upstream.PrimitiveCharacterIntervals

/-! Analytic and reciprocal-totient estimates shared by the two conductor ranges. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Set
open scoped Interval

noncomputable def laplaceSineIntegrand (u t : ℝ) : ℝ :=
  Real.exp (-u * t) * Real.sin u

noncomputable def dirichletSineRemainderIntegrand (X t : ℝ) : ℝ :=
  Real.exp (-X * t) * (Real.cos X + t * Real.sin X) / (1 + t ^ 2)

theorem abs_cos_add_mul_sin_le_sqrt (X t : ℝ) :
    |Real.cos X + t * Real.sin X| ≤ Real.sqrt (1 + t ^ 2) := by
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (t * Real.cos X - Real.sin X), Real.cos_sq_add_sin_sq X]

theorem norm_dirichletSineRemainderIntegrand_le_exp (X t : ℝ) :
    ‖dirichletSineRemainderIntegrand X t‖ ≤ Real.exp (-X * t) := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + t ^ 2) ≤ 1 + t ^ 2 := by
    rw [Real.sqrt_le_left hden.le]
    nlinarith [sq_nonneg t]
  rw [dirichletSineRemainderIntegrand, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos hden]
  calc
    Real.exp (-X * t) * |Real.cos X + t * Real.sin X| / (1 + t ^ 2)
        ≤ Real.exp (-X * t) * Real.sqrt (1 + t ^ 2) / (1 + t ^ 2) := by
          gcongr
          exact abs_cos_add_mul_sin_le_sqrt X t
    _ ≤ Real.exp (-X * t) * (1 + t ^ 2) / (1 + t ^ 2) := by gcongr
    _ = Real.exp (-X * t) := by field_simp

theorem integrableOn_dirichletSineRemainderIntegrand_Ioi {X : ℝ} (hX : 0 < X) :
    IntegrableOn (dirichletSineRemainderIntegrand X) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0).mono' ?_ ?_
  · unfold dirichletSineRemainderIntegrand
    exact ((by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-X * t) * (Real.cos X + t * Real.sin X)).div
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2)
      (fun t ↦ by positivity)).aestronglyMeasurable
  filter_upwards with t
  exact norm_dirichletSineRemainderIntegrand_le_exp X t

theorem integral_laplaceSineIntegrand {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, laplaceSineIntegrand u t = Real.sinc u := by
  unfold laplaceSineIntegrand
  rw [integral_mul_const, integral_exp_mul_Ioi (a := -u) (by linarith)]
  rw [Real.sinc_of_ne_zero hu.ne']
  simp
  field_simp

theorem integral_norm_laplaceSineIntegrand_le_one {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, ‖laplaceSineIntegrand u t‖ ≤ 1 := by
  calc
    ∫ t in Ioi 0, ‖laplaceSineIntegrand u t‖ =
        (∫ t in Ioi 0, Real.exp (-u * t)) * |Real.sin u| := by
          unfold laplaceSineIntegrand
          simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [integral_mul_const]
    _ = |Real.sin u| / u := by
      rw [integral_exp_mul_Ioi (a := -u) (by linarith)]
      simp
      field_simp
    _ ≤ 1 := by
      rw [div_le_one hu]
      simpa [abs_of_pos hu] using (Real.abs_sin_le_abs : |Real.sin u| ≤ |u|)

theorem integrable_laplaceSineIntegrand_prod (X : ℝ) :
    Integrable (Function.uncurry laplaceSineIntegrand)
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry laplaceSineIntegrand)
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioi 0))) := by
    unfold laplaceSineIntegrand Function.uncurry
    fun_prop
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    simpa [laplaceSineIntegrand] using
      (integrableOn_exp_mul_Ioi (a := -u) (by linarith) 0).mul_const (Real.sin u)
  · refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
      hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_norm_laplaceSineIntegrand_le_one hu.1

theorem hasDerivAt_laplaceSineAntiderivative (t u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦
        -Real.exp (-v * t) * (Real.cos v + t * Real.sin v) / (1 + t ^ 2))
      (laplaceSineIntegrand u t) u := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-v * t))
      (-t * Real.exp (-u * t)) u := by
    simpa only [Pi.neg_apply, id_eq, mul_neg, neg_mul, one_mul, mul_one, mul_comm] using
      ((hasDerivAt_id u).neg.mul_const t).exp
  have htrig : HasDerivAt (fun v : ℝ ↦ Real.cos v + t * Real.sin v)
      (-Real.sin u + t * Real.cos u) u :=
    (Real.hasDerivAt_cos u).add ((Real.hasDerivAt_sin u).const_mul t)
  have hvalue :
      -((-t * Real.exp (-u * t)) * (Real.cos u + t * Real.sin u) +
          Real.exp (-u * t) * (-Real.sin u + t * Real.cos u)) / (1 + t ^ 2) =
        laplaceSineIntegrand u t := by
    unfold laplaceSineIntegrand
    field_simp [hden]
    ring_nf
  exact (by
    simpa only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, neg_mul] using
      ((hexp.mul htrig).neg.div_const (1 + t ^ 2)).congr_deriv hvalue)

theorem intervalIntegral_laplaceSineIntegrand (X t : ℝ) :
    ∫ u in (0 : ℝ)..X, laplaceSineIntegrand u t =
      (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_laplaceSineAntiderivative t u)
    (Continuous.intervalIntegrable (by unfold laplaceSineIntegrand; fun_prop) 0 X)]
  simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul]
  ring

theorem integral_sinc_eq_pi_div_two_sub_remainder {X : ℝ} (hX : 0 < X) :
    ∫ u in (0 : ℝ)..X, Real.sinc u =
      Real.pi / 2 - ∫ t in Ioi 0, dirichletSineRemainderIntegrand X t := by
  have hprod := integrable_laplaceSineIntegrand_prod X
  have hprod' : Integrable (Function.uncurry laplaceSineIntegrand)
      ((volume.restrict (uIoc 0 X)).prod (volume.restrict (Ioi 0))) := by
    simpa [uIoc_of_le hX.le] using hprod
  have hswap := MeasureTheory.intervalIntegral_integral_swap hprod'
  have hleft :
      (∫ u in (0 : ℝ)..X, ∫ t in Ioi 0, laplaceSineIntegrand u t) =
        ∫ u in (0 : ℝ)..X, Real.sinc u := by
    apply intervalIntegral.integral_congr_Ioo_of_le hX.le
    intro u hu
    exact integral_laplaceSineIntegrand hu.1
  have hright :
      (∫ t in Ioi 0, ∫ u in (0 : ℝ)..X, laplaceSineIntegrand u t) =
        Real.pi / 2 - ∫ t in Ioi 0, dirichletSineRemainderIntegrand X t := by
    simp_rw [intervalIntegral_laplaceSineIntegrand]
    have hbase : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    have hrem := integrableOn_dirichletSineRemainderIntegrand_Ioi hX
    rw [show (fun t : ℝ ↦
          (1 - Real.exp (-X * t) * (Real.cos X + t * Real.sin X)) / (1 + t ^ 2)) =
        (fun t ↦ (1 + t ^ 2)⁻¹ - dirichletSineRemainderIntegrand X t) by
          funext t
          rw [dirichletSineRemainderIntegrand]
          ring]
    rw [integral_sub hbase hrem, integral_Ioi_inv_one_add_sq]
    simp
  rw [← hleft, hswap, hright]

theorem abs_integral_sinc_sub_pi_div_two_le_inv
    {X : ℝ} (hX : 0 < X) :
    |(∫ u in (0 : ℝ)..X, Real.sinc u) - Real.pi / 2| ≤ X ^ (-1 : ℤ) := by
  rw [integral_sinc_eq_pi_div_two_sub_remainder hX]
  have hrem := integrableOn_dirichletSineRemainderIntegrand_Ioi hX
  calc
    |(Real.pi / 2 - ∫ t in Ioi 0, dirichletSineRemainderIntegrand X t) - Real.pi / 2| =
        |∫ t in Ioi 0, dirichletSineRemainderIntegrand X t| := by ring_nf; simp
    _ ≤ ∫ t in Ioi 0, ‖dirichletSineRemainderIntegrand X t‖ :=
      by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm
            (dirichletSineRemainderIntegrand X) (μ := volume.restrict (Ioi 0)))
    _ ≤ ∫ t in Ioi 0, Real.exp (-X * t) := by
      exact integral_mono_ae hrem.norm
        (integrableOn_exp_mul_Ioi (a := -X) (by linarith) 0)
        (ae_of_all _ fun t ↦ norm_dirichletSineRemainderIntegrand_le_exp X t)
    _ = X ^ (-1 : ℤ) := by
      rw [integral_exp_mul_Ioi (a := -X) (by linarith)]
      simp [zpow_neg]

theorem abs_integral_sinc_sub_sign_pi_div_two_le_inv_abs
    {X : ℝ} (hX : X ≠ 0) :
    |(∫ u in (0 : ℝ)..X, Real.sinc u) -
      Real.sign X * (Real.pi / 2)| ≤ |X| ^ (-1 : ℤ) := by
  rcases lt_or_gt_of_ne hX with hXneg | hXpos
  · have h := abs_integral_sinc_sub_pi_div_two_le_inv
      (X := -X) (by linarith)
    have hneg : (∫ u in (0 : ℝ)..(-X), Real.sinc u) =
        -(∫ u in (0 : ℝ)..X, Real.sinc u) := by
      simpa only [Real.sinc_neg, neg_zero, neg_neg,
        intervalIntegral.integral_symm X 0] using
        (intervalIntegral.integral_comp_neg Real.sinc (a := 0) (b := -X))
    simp only [hneg, sub_eq_add_neg, ← neg_add, abs_neg] at h
    simpa [Real.sign_of_neg hXneg, abs_of_neg hXneg] using h
  · simpa [Real.sign_of_pos hXpos, abs_of_pos hXpos] using
      abs_integral_sinc_sub_pi_div_two_le_inv hXpos

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem card_primitiveCharacters_le_totient
    {q : ℕ} (hq : 0 < q) :
    Fintype.card (primitiveCharacters q) ≤ q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    Fintype.card (primitiveCharacters q) ≤
        Fintype.card (DirichletCharacter ℂ q) :=
      Fintype.card_subtype_le _
    _ = Nat.card (DirichletCharacter ℂ q) :=
      Nat.card_eq_fintype_card.symm
    _ = q.totient :=
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem one_div_nat_sq_le_two_mul_telescoping
    {m : ℕ} (hm : 0 < m) :
    (1 : ℝ) / (m : ℝ) ^ 2 ≤
      2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmOneR : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne')
  have hm1R : (0 : ℝ) < m + 1 := by positivity
  field_simp [ne_of_gt hmR, ne_of_gt hm1R]
  ring_nf
  nlinarith

theorem sum_Ico_one_div_nat_sq_le
    {D Q : ℕ} (hD : 0 < D) (hDQ : D ≤ Q) :
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
      2 / (D : ℝ) := by
  calc
    (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Ico D Q,
          2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact one_div_nat_sq_le_two_mul_telescoping
        (lt_of_lt_of_le hD (Finset.mem_Ico.mp hm).1)
    _ = 2 * ((1 : ℝ) / D - 1 / Q) := by
      rw [← Finset.mul_sum]
      have htel := Finset.sum_Ico_sub (fun m : ℕ => -((1 : ℝ) / m)) hDQ
      simpa only [neg_sub_neg, Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : ℝ => 2 * x) htel
    _ ≤ 2 / (D : ℝ) := by
      have hQnonneg : (0 : ℝ) ≤ 1 / Q := by positivity
      have hle : 2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hQnonneg) (by norm_num)
      calc
        2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) := hle
        _ = 2 / (D : ℝ) := by ring

theorem squarefree_le_totient_mul_card_divisors
    {n : ℕ} (hn : Squarefree n) :
    n ≤ n.totient * n.divisors.card := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn0), one_mul]
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, 2 := by
    rw [Nat.card_divisors hn0]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  calc
    n = ∏ p ∈ n.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree hn).symm
    _ ≤ ∏ p ∈ n.primeFactors, ((p - 1) * 2) := by
      refine Finset.prod_le_prod (fun p hp => Nat.zero_le _) ?_
      intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = (∏ p ∈ n.primeFactors, (p - 1)) *
        ∏ p ∈ n.primeFactors, 2 := by
      rw [Finset.prod_mul_distrib]
    _ = n.totient * n.divisors.card := by rw [htot, hcard]

theorem inv_totient_le_card_divisors_div
    {n : ℕ} (hn : Squarefree n) :
    (Nat.totient n : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / n := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  rw [inv_eq_one_div, div_le_div_iff₀
    (by exact_mod_cast Nat.totient_pos.mpr hnpos) (by exact_mod_cast hnpos)]
  exact_mod_cast (by simpa [mul_comm] using squarefree_le_totient_mul_card_divisors hn)

noncomputable def squarefreeInvNatTotientSum (Q : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ Finset.Icc 1 Q,
    if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0

def boundedPositiveProductPairs (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter
    (fun ab => ab.1 * ab.2 ≤ Q)

theorem sum_card_divisors_div_sq_eq_productPairSum (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) =
      ∑ ab ∈ boundedPositiveProductPairs Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
  have h := sum_divisors_up_to_eq_sum_positiveFactorPairs (Q := Q)
    (fun n _ => (1 : ℝ) / (n : ℝ) ^ 2)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, Nat.cast_mul, mul_pow] at h
  simpa only [boundedPositiveProductPairs, positiveFactorPairs,
    ← Finset.Icc_add_one_left_eq_Ioc, Nat.zero_add] using h

theorem sum_card_divisors_div_sq_le_four (Q : ℕ) :
    (∑ n ∈ Finset.Icc 1 Q, (n.divisors.card : ℝ) / (n : ℝ) ^ 2) ≤ 4 := by
  rw [sum_card_divisors_div_sq_eq_productPairSum]
  calc
    (∑ ab ∈ boundedPositiveProductPairs Q,
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) ≤
        ∑ ab ∈ (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q),
          (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro ab hab habNot
        positivity
    _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
      rw [Finset.sum_product]
      calc
        (∑ a ∈ Finset.Icc 1 Q, ∑ b ∈ Finset.Icc 1 Q,
            (1 : ℝ) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
            ∑ a ∈ Finset.Icc 1 Q,
              ((1 : ℝ) / (a : ℝ) ^ 2) *
                (∑ b ∈ Finset.Icc 1 Q, (1 : ℝ) / (b : ℝ) ^ 2) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          ring
        _ = (∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℝ) ^ 2) ^ 2 := by
          rw [← Finset.sum_mul, pow_two]
    _ ≤ 4 := by
      have htail := sum_Ico_one_div_nat_sq_le (D := 1) (Q := Q + 1)
        Nat.zero_lt_one (by omega)
      have hsum : (∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2) ≤ 2 := by
        have hinterval : Finset.Ico 1 (Q + 1) = Finset.Icc 1 Q := by
          ext x
          simp
        rw [hinterval] at htail
        norm_num at htail
        simpa only [one_div] using htail
      have hnonneg : 0 ≤ ∑ a ∈ Finset.Icc 1 Q,
          (1 : ℝ) / (a : ℝ) ^ 2 := by
        apply Finset.sum_nonneg
        intro a ha
        exact div_nonneg zero_le_one (sq_nonneg (a : ℝ))
      nlinarith

theorem squarefreeInvNatTotientSum_le_four (Q : ℕ) :
    squarefreeInvNatTotientSum Q ≤ 4 := by
  unfold squarefreeInvNatTotientSum
  calc
    (∑ d ∈ Finset.Icc 1 Q,
        if Squarefree d then (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) ≤
        ∑ d ∈ Finset.Icc 1 Q,
          (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases hsq : Squarefree d
      · rw [if_pos hsq]
        have hinv := inv_totient_le_card_divisors_div hsq
        have hdNonneg : (0 : ℝ) ≤ 1 / d := by positivity
        calc
          (1 : ℝ) / ((d : ℝ) * Nat.totient d) =
              (1 / (d : ℝ)) * (Nat.totient d : ℝ)⁻¹ := by ring
          _ ≤ (1 / (d : ℝ)) * ((d.divisors.card : ℝ) / d) :=
            mul_le_mul_of_nonneg_left hinv hdNonneg
          _ = (d.divisors.card : ℝ) / (d : ℝ) ^ 2 := by ring
      · rw [if_neg hsq]
        positivity
    _ ≤ 4 := sum_card_divisors_div_sq_le_four Q

theorem squarefree_div_totient_eq_sum_divisors_inv_totient
    {n : ℕ} (hn : Squarefree n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ a ∈ n.divisors, (Nat.totient a : ℝ)⁻¹ := by
  classical
  have hn0 : n ≠ 0 := hn.ne_zero
  have hterm : ∀ a ∈ n.divisors,
      (Nat.totient a : ℝ)⁻¹ =
        (Nat.totient (n / a) : ℝ) / (Nat.totient n : ℝ) := by
    intro a ha
    have hadvd : a ∣ n := Nat.dvd_of_mem_divisors ha
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' hadvd
    have hcop : Nat.Coprime a (n / a) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [hmul]
    have hphi : Nat.totient n =
        Nat.totient a * Nat.totient (n / a) := by
      calc
        Nat.totient n = Nat.totient (a * (n / a)) :=
          congrArg Nat.totient hmul.symm
        _ = Nat.totient a * Nat.totient (n / a) := Nat.totient_mul hcop
    have hapos : 0 < a := Nat.pos_of_mem_divisors ha
    have hqpos : 0 < n / a := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hadvd) hapos
    have hphiA0 : (Nat.totient a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hapos))
    have hphiQ0 : (Nat.totient (n / a) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hqpos))
    rw [hphi]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_div]
  have hsum : (∑ a ∈ n.divisors,
      (Nat.totient (n / a) : ℝ)) = (n : ℝ) := by
    exact_mod_cast
      (Nat.sum_div_divisors n Nat.totient).trans (Nat.sum_totient n)
  rw [hsum]

theorem div_totient_eq_radical_div_totient_radical {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) =
      ((UniqueFactorizationMonoid.radical (M := ℕ) n : ℕ) : ℝ) /
        (Nat.totient
          (UniqueFactorizationMonoid.radical (M := ℕ) n) : ℝ) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hphiNQ : (n.totient : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hphiRQ : (r.totient : ℚ) =
      (r : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors r]
    congr 2
    exact Nat.primeFactors_radical n
  have hphiN : (n.totient : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiNQ
  have hphiR : (r.totient : ℝ) =
      (r : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) hphiRQ
  have hphiN0 : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hphiR0 : (r.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hr).ne'
  apply (div_eq_div_iff hphiN0 hphiR0).2
  rw [hphiN, hphiR]
  ring

theorem inv_totient_eq_sum_squarefree_divisors
    {n : ℕ} (hn : 0 < n) :
    (Nat.totient n : ℝ)⁻¹ =
      ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
  let r : ℕ := UniqueFactorizationMonoid.radical (M := ℕ) n
  have hr : 0 < r := Nat.radical_pos n
  have hratio := div_totient_eq_radical_div_totient_radical hn
  have hfilter : n.divisors.filter Squarefree = r.divisors := by
    ext d
    constructor
    · intro hd
      have hdf := Finset.mem_filter.mp hd
      have hdn := (Nat.mem_divisors.mp hdf.1).1
      have hdr : d ∣ r :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hdf.2.isRadical hn.ne').2 hdn
      exact Nat.mem_divisors.mpr ⟨hdr, (Nat.radical_pos n).ne'⟩
    · intro hd
      have hdr := (Nat.mem_divisors.mp hd).1
      have hsq : Squarefree d :=
        UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd hdr
      have hdn : d ∣ n :=
        (UniqueFactorizationMonoid.dvd_radical_iff
          hsq.isRadical hn.ne').1 hdr
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, hsq⟩
  have hsum := squarefree_div_totient_eq_sum_divisors_inv_totient
    (UniqueFactorizationMonoid.squarefree_radical (a := n))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    (Nat.totient n : ℝ)⁻¹ =
        (1 / (n : ℝ)) * ((n : ℝ) / Nat.totient n) := by field_simp
    _ = (1 / (n : ℝ)) * ((r : ℝ) / Nat.totient r) := by
      rw [show r = UniqueFactorizationMonoid.radical (M := ℕ) n by rfl]
      rw [hratio]
    _ = (1 / (n : ℝ)) *
        ∑ d ∈ r.divisors, (Nat.totient d : ℝ)⁻¹ := by rw [hsum]
    _ = ∑ d ∈ n.divisors.filter Squarefree,
        (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      rw [hfilter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring

def squarefreePositiveDivisors (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter Squarefree

noncomputable def reciprocalTotientPrefix (K : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Ioc 0 K, (Nat.totient k : ℝ)⁻¹

theorem reciprocalTotientPrefix_le_coefficient_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤
      squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
  classical
  let S : Finset (Σ _n : ℕ, ℕ) :=
    (Finset.Ioc 0 K).sigma (fun n => n.divisors.filter Squarefree)
  let f : (Σ _n : ℕ, ℕ) → ℕ × ℕ :=
    fun x => (x.2, x.1 / x.2)
  let A : Finset ℕ := squarefreePositiveDivisors K
  let B : Finset ℕ := Finset.Icc 1 K
  let g : ℕ × ℕ → ℝ := fun ab =>
    (1 : ℝ) / ((ab.1 : ℝ) * Nat.totient ab.1) * (1 / (ab.2 : ℝ))
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have hxmem := Finset.mem_sigma.mp hx
    have hymem := Finset.mem_sigma.mp hy
    have hd : x.2 = y.2 := congrArg Prod.fst hxy
    have hprod : x.2 * (x.1 / x.2) = y.2 * (y.1 / y.2) :=
      congrArg (fun z : ℕ × ℕ => z.1 * z.2) hxy
    apply Sigma.ext
    · calc
        x.1 = x.2 * (x.1 / x.2) :=
          (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
            (Finset.mem_filter.mp hxmem.2).1)).symm
        _ = y.2 * (y.1 / y.2) := hprod
        _ = y.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
          (Finset.mem_filter.mp hymem.2).1)
    · simp [hd]
  have himage : S.image f ⊆ A ×ˢ B := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxmem := Finset.mem_sigma.mp hx
    have hn := Finset.mem_Ioc.mp hxmem.1
    have hdmem := Finset.mem_filter.mp hxmem.2
    have hdvd := Nat.dvd_of_mem_divisors hdmem.1
    have hnpos : 0 < x.1 := hn.1
    have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hdvd hnpos
    have hdle : x.2 ≤ x.1 := Nat.le_of_dvd hnpos hdvd
    have hmpos : 0 < x.1 / x.2 := Nat.div_pos hdle hdpos
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hdpos, hdle.trans hn.2⟩, hdmem.2⟩, ?_⟩
    exact Finset.mem_Icc.mpr
      ⟨hmpos, (Nat.div_le_self _ _).trans hn.2⟩
  calc
    reciprocalTotientPrefix K =
        ∑ n ∈ Finset.Ioc 0 K,
          ∑ d ∈ n.divisors.filter Squarefree,
            (1 : ℝ) / ((n : ℝ) * Nat.totient d) := by
      unfold reciprocalTotientPrefix
      apply Finset.sum_congr rfl
      intro n hn
      exact inv_totient_eq_sum_squarefree_divisors (Finset.mem_Ioc.mp hn).1
    _ = ∑ x ∈ S, (1 : ℝ) / ((x.1 : ℝ) * Nat.totient x.2) := by
      unfold S
      rw [Finset.sum_sigma']
    _ = ∑ x ∈ S, g (f x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxmem := Finset.mem_sigma.mp hx
      have hdvd := Nat.dvd_of_mem_divisors
        (Finset.mem_filter.mp hxmem.2).1
      have hprod : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hdvd
      have hprodR : (x.1 : ℝ) =
          (x.2 : ℝ) * (x.1 / x.2 : ℕ) := by
        exact_mod_cast hprod.symm
      dsimp [g, f]
      rw [hprodR]
      ring
    _ = ∑ z ∈ S.image f, g z := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact hinj ha hb hab
    _ ≤ ∑ z ∈ A ×ˢ B, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg himage
      intro z hz hznot
      unfold g
      positivity
    _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
      unfold A B g squarefreePositiveDivisors
      rw [Finset.sum_product]
      calc
        (∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
            ∑ m ∈ Finset.Icc 1 K,
              (1 : ℝ) / ((d : ℝ) * Nat.totient d) *
                (1 / (m : ℝ))) =
            ∑ d ∈ (Finset.Icc 1 K).filter Squarefree,
              ((1 : ℝ) / ((d : ℝ) * Nat.totient d)) *
                (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mul_sum]
        _ = (∑ d ∈ Finset.Icc 1 K,
              if Squarefree d then
                (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) *
            (∑ m ∈ Finset.Icc 1 K, (1 / (m : ℝ))) := by
          rw [← Finset.sum_filter]
          rw [Finset.sum_mul]
        _ = squarefreeInvNatTotientSum K * ((harmonic K : ℚ) : ℝ) := by
          rw [show (∑ d ∈ Finset.Icc 1 K,
                if Squarefree d then
                  (1 : ℝ) / ((d : ℝ) * Nat.totient d) else 0) =
              squarefreeInvNatTotientSum K by rfl]
          rw [harmonic_eq_sum_Icc]
          norm_num [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem reciprocalTotientPrefix_le_four_mul_harmonic (K : ℕ) :
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
  (reciprocalTotientPrefix_le_coefficient_mul_harmonic K).trans
    (mul_le_mul_of_nonneg_right (squarefreeInvNatTotientSum_le_four K)
      (by unfold harmonic; positivity))

theorem reciprocalTotientPrefix_le_four_mul_one_add_log
    {K : ℕ} (hK : 0 < K) :
    reciprocalTotientPrefix K ≤ 4 * (1 + Real.log K) := by
  calc
    reciprocalTotientPrefix K ≤ 4 * ((harmonic K : ℚ) : ℝ) :=
      reciprocalTotientPrefix_le_four_mul_harmonic K
    _ ≤ 4 * (1 + Real.log K) := by
      apply mul_le_mul_of_nonneg_left
      · have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
        simpa [ne_of_gt hKreal] using harmonic_le_one_add_log K
      · norm_num

theorem inv_totient_mul_le_mul_inv_totient
    {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    ((d * k).totient : ℝ)⁻¹ ≤
      (d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ := by
  rw [← mul_inv]
  exact inv_anti₀
    (by exact_mod_cast mul_pos (Nat.totient_pos.mpr hd) (Nat.totient_pos.mpr hk))
    (by exact_mod_cast Nat.totient_super_multiplicative d k)

theorem sum_inv_totient_mul_le_inv_totient_mul_sum
    (Q d : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.Ioc 0 (Q / d),
      ((d * k).totient : ℝ)⁻¹) ≤
      (d.totient : ℝ)⁻¹ *
        ∑ k ∈ Finset.Ioc 0 (Q / d),
          (k.totient : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k hk =>
    inv_totient_mul_le_mul_inv_totient hd (Finset.mem_Ioc.mp hk).1

theorem primitiveCharacter_ne_one_of_one_lt
    {d : ℕ} (hd : 1 < d) (ψ : primitiveCharacters d) :
    ψ.1 ≠ (1 : DirichletCharacter ℂ d) := by
  let : NeZero d := ⟨by omega⟩
  intro hψ
  have hconductorOne : ψ.1.conductor = 1 :=
    (DirichletCharacter.eq_one_iff_conductor_eq_one).mp hψ
  have hconductorLevel : ψ.1.conductor = d :=
    (DirichletCharacter.isPrimitive_def ψ.1).mp ψ.2
  omega

theorem centeredTwistedChebyshevSum_eq_twisted_of_primitive
    {y d : ℕ} (hd : 1 < d) (ψ : primitiveCharacters d) :
    centeredTwistedChebyshevSum y d ψ.1 =
      twistedChebyshevSum y d ψ.1 := by
  classical
  simp [centeredTwistedChebyshevSum,
    primitiveCharacter_ne_one_of_one_lt hd ψ]

noncomputable def primitiveRawEndpointMaximum
    (x d : ℕ) (ψ : primitiveCharacters d) : ℝ :=
  if hx : 2 ≤ x then
    (Finset.Icc 2 x).sup' (weightedEndpointRange_nonempty hx)
      (fun y ↦ ‖twistedChebyshevSum y d ψ.1‖)
  else 0

noncomputable def primitiveCharacterOne : primitiveCharacters 1 :=
  ⟨(1 : DirichletCharacter ℂ 1),
    DirichletCharacter.isPrimitive_one_level_one⟩

noncomputable local instance primitiveCharactersOneUnique :
    Unique (primitiveCharacters 1) where
  default := primitiveCharacterOne
  uniq chi := by
    apply Subtype.ext
    exact DirichletCharacter.level_one chi.1

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped ArithmeticFunction.vonMangoldt

theorem norm_twistedChebyshevSum_le_psi
    (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    ‖twistedChebyshevSum y q chi‖ ≤ Chebyshev.psi y := by
  rw [twistedChebyshevSum, Chebyshev.psi, Nat.floor_natCast,
    ← Finset.Icc_succ_left_eq_Ioc]
  apply norm_sum_le_of_le
  intro n _hn
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (chi.norm_le_one n)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem sum_primitiveCenteredEndpointMaximum_nonneg (x d : ℕ) :
    0 ≤ ∑ ψ : primitiveCharacters d,
      primitiveCenteredEndpointMaximum x d ψ := by
  apply Finset.sum_nonneg
  intro ψ hψ
  unfold primitiveCenteredEndpointMaximum
  split_ifs with hx
  · exact (norm_nonneg _).trans (Finset.le_sup'
      (fun y ↦ ‖centeredTwistedChebyshevSum y d ψ.1‖)
      (weightedEndpointRange_nonempty hx).choose_spec)
  · rfl

theorem primitiveCenteredEndpointMaximum_eq_raw
    (x : ℕ) {d : ℕ} (hd : 1 < d)
    (ψ : primitiveCharacters d) :
    primitiveCenteredEndpointMaximum x d ψ =
      primitiveRawEndpointMaximum x d ψ := by
  classical
  unfold primitiveCenteredEndpointMaximum primitiveRawEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_congr (weightedEndpointRange_nonempty hx) rfl
    intro y hy
    rw [centeredTwistedChebyshevSum_eq_twisted_of_primitive hd ψ]
  · rfl

end PrimeGap186
