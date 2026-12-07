/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.DirichletLogDerivative

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

theorem exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t : ℝ) (s : ℂ),
            s ∈ closedBall ((2 : ℂ) + t * I) 3 →
              DirichletCharacter.LFunction chi s ≠ 0 →
                ‖logDeriv (DirichletCharacter.LFunction chi) s -
                    ∑ᶠ rho : ℂ,
                      ((MeromorphicOn.divisor
                        (DirichletCharacter.LFunction chi)
                        (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) /
                          (s - rho)‖ ≤
                  16 * ((A : ℝ) *
                    Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_LFunction_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t s hs hLs
  let c : ℂ := (2 : ℂ) + t * I
  let B : ℝ := (q : ℝ) * (|t| + 2)
  let M : ℝ := (A : ℝ) * Real.log B
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hT2 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
  have hB4 : (4 : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have hM : 0 ≤ M := by
    exact mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
  have hchi_ne : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction chi)
      (closedBall c (4 * (3 : ℝ))) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hchi_ne).analyticAt z
  have hc : DirichletCharacter.LFunction chi c ≠ 0 := by
    have hc_re : 1 < c.re := by simp [c]
    rw [DirichletCharacter.LFunction_eq_LSeries chi hc_re]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hc_re
  have hbound : ∀ z ∈ sphere c (4 * (3 : ℝ)),
      ‖DirichletCharacter.LFunction chi z‖ ≤
        Real.exp M * ‖DirichletCharacter.LFunction chi c‖ := by
    intro z hz
    norm_num at hz
    simpa [c, M, B] using
      hgrowth q hq chi hchi t z (by simpa [c] using hz)
  have hfixed := norm_logDeriv_sub_divisor_finsum_le
    (f := DirichletCharacter.LFunction chi) (c := c) (s := s)
    (R := (3 : ℝ)) (M := M) (by norm_num) hM hf hc hbound
    (by simpa [c] using hs) hLs
  rw [show (2 : ℝ) * 3 = 6 by norm_num] at hfixed
  simpa [c, M, B] using hfixed

theorem exists_nat_norm_logDeriv_LFunction_sub_radiusSix_analyticOrder_finsum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t : ℝ) (s : ℂ),
            s ∈ closedBall ((2 : ℂ) + t * I) 3 →
              DirichletCharacter.LFunction chi s ≠ 0 →
                ‖logDeriv (DirichletCharacter.LFunction chi) s -
                    ∑ᶠ rho : ℂ,
                      ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
                          analyticOrderNatAt
                            (DirichletCharacter.LFunction chi) rho
                        else 0 : ℕ) : ℂ) / (s - rho)‖ ≤
                  16 * ((A : ℝ) *
                    Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
  obtain ⟨A, hA, hbound⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t s hs hLs
  rw [← finsum_divisor_LFunction_radiusSix_eq hq chi hchi t s]
  exact hbound q hq chi hchi t s hs hLs

theorem radiusSixAnalyticOrder_hasFiniteSupport
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) :
    Function.HasFiniteSupport fun rho : ℂ =>
      if dist rho ((2 : ℂ) + t * I) ≤ 6 then
        analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
      else 0 := by
  apply (divisor_LFunction_closedBall_support_finite
    (character_ne_one_of_isPrimitive hq chi hchi)
    ((2 : ℂ) + t * I) 6).subset
  intro rho hrho
  rw [Function.mem_support] at hrho ⊢
  rw [divisor_LFunction_radiusSix_apply hq chi hchi t rho]
  exact_mod_cast hrho

theorem selected_radiusSix_subdivisor_sum_le_re_analyticOrder_finsum
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) (s : ℂ) (hs : 1 ≤ s.re) (Z : ℂ →₀ ℕ)
    (hZ : ∀ rho : ℂ,
      Z rho ≤
        if dist rho ((2 : ℂ) + t * I) ≤ 6 then
          analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
        else 0) :
    Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤
      (∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
            analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
          else 0 : ℕ) : ℂ) / (s - rho)).re := by
  let m : ℂ → ℕ := fun rho =>
    if dist rho ((2 : ℂ) + t * I) ≤ 6 then
      analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
    else 0
  have hm : (Function.support m).Finite :=
    radiusSixAnalyticOrder_hasFiniteSupport hq chi hchi t
  have hZsupport : Z.support ⊆ hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support]
    intro hmrho
    have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    exact Finsupp.mem_support_iff.mp hrho hZrho
  have hfullSupport :
      Function.support (fun rho : ℂ => (m rho : ℂ) / (s - rho)) ⊆
        hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support] at hrho ⊢
    exact fun hmrho => hrho (by simp [hmrho])
  have hfullSum :
      (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)) =
        ∑ rho ∈ hm.toFinset, (m rho : ℂ) / (s - rho) :=
    finsum_eq_sum_of_support_subset
      (fun rho : ℂ => (m rho : ℂ) / (s - rho)) hfullSupport
  rw [Finsupp.sum_of_support_subset Z hZsupport _ (by simp)]
  change (∑ rho ∈ hm.toFinset,
      (Z rho : ℝ) * ((s - rho)⁻¹).re) ≤
    (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)).re
  rw [hfullSum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro rho _
  by_cases hmrho : m rho = 0
  · have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    simp [hZrho, hmrho]
  · have hzero : DirichletCharacter.LFunction chi rho = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (by
        dsimp [m] at hmrho
        split at hmrho
        · exact hmrho
        · exact False.elim (hmrho rfl))
    have hrho : rho.re < 1 :=
      LFunction_zero_re_lt_one_of_isPrimitive hq chi hchi hzero
    have hinv : 0 ≤ ((s - rho)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (by simp only [Complex.sub_re]; linarith)
        (Complex.normSq_nonneg _)
    have hcoeff : (Z rho : ℝ) ≤ (m rho : ℝ) := by
      exact_mod_cast hZ rho
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hcoeff hinv

theorem exists_nat_selected_radiusSix_subdivisor_sum_sub_le_re_logDeriv_LFunction :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
            1 ≤ sigma → sigma ≤ 2 →
              DirichletCharacter.LFunction chi
                  ((sigma : ℂ) + t * I) ≠ 0 →
                (∀ rho : ℂ,
                  Z rho ≤
                    if dist rho ((2 : ℂ) + t * I) ≤ 6 then
                      analyticOrderNatAt
                        (DirichletCharacter.LFunction chi) rho
                    else 0) →
                  Z.sum (fun rho m =>
                      (m : ℝ) *
                        ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                      16 * ((A : ℝ) *
                        Real.log ((q : ℝ) * (|t| + 2))) / 3 ≤
                    (logDeriv (DirichletCharacter.LFunction chi)
                      ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hfixed⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_analyticOrder_finsum_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t sigma Z hsigma1 hsigma2 hLs hZ
  let s : ℂ := (sigma : ℂ) + t * I
  let E : ℝ :=
    16 * ((A : ℝ) * Real.log ((q : ℝ) * (|t| + 2))) / 3
  let S : ℂ := ∑ᶠ rho : ℂ,
    ((if dist rho ((2 : ℂ) + t * I) ≤ 6 then
        analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
      else 0 : ℕ) : ℂ) / (s - rho)
  have hsball : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff :
        s - ((2 : ℂ) + t * I) = ((sigma - 2 : ℝ) : ℂ) := by
      simp [s]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsre : 1 ≤ s.re := by
    simpa [s] using hsigma1
  have hnorm :
      ‖logDeriv (DirichletCharacter.LFunction chi) s - S‖ ≤ E := by
    simpa [S, E] using
      hfixed q hq chi hchi t s hsball (by simpa [s] using hLs)
  have hselected :
      Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤ S.re := by
    simpa [S] using
      selected_radiusSix_subdivisor_sum_le_re_analyticOrder_finsum
        hq chi hchi t s hsre Z hZ
  have hnormSwap :
      ‖S - logDeriv (DirichletCharacter.LFunction chi) s‖ ≤ E := by
    rw [norm_sub_rev]
    exact hnorm
  have hreal :
      (S - logDeriv (DirichletCharacter.LFunction chi) s).re ≤
        ‖S - logDeriv (DirichletCharacter.LFunction chi) s‖ :=
    Complex.re_le_norm _
  have hresult :
      Z.sum (fun rho m =>
          (m : ℝ) * (((s - rho)⁻¹).re)) - E ≤
        (logDeriv (DirichletCharacter.LFunction chi) s).re := by
    rw [Complex.sub_re] at hreal
    linarith
  simpa [s, E] using hresult

theorem IsPrimitiveNontrivialLFunctionZero.LFunction_eq_zero
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0)) :
    DirichletCharacter.LFunction chi rho = 0 := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi rho
    (.inr (Nat.ne_of_gt hrho.1)), hrho.2.2, zero_div]

theorem IsPrimitiveNontrivialLFunctionZero.re_pos
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0)) :
    0 < rho.re := by
  by_contra hrhoRe
  have hchi_ne : chi ≠ 1 :=
    character_ne_one_of_isPrimitive hrho.1 chi hrho.2.1
  have hq0 : (q : ℂ) ≠ 0 := by
    exact_mod_cast NeZero.ne q
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hrho.2.1]
    exact one_ne_zero
  have hfun := hrho.2.1.completedLFunction_one_sub (1 - rho)
  have hinvzero :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
    rw [show 1 - (1 - rho) = rho by ring] at hfun
    rw [show 1 - rho - 1 / 2 = 1 / 2 - rho by ring] at hfun
    have hpow : (q : ℂ) ^ ((1 / 2 : ℂ) - rho) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl hq0)
    exact (mul_eq_zero.mp (hfun.symm.trans hrho.2.2)).resolve_left
      (mul_ne_zero hpow hroot)
  have hLzero : DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
      (1 - rho) (.inr (Nat.ne_of_gt hrho.1)), hinvzero, zero_div]
  exact ((chi⁻¹).LFunction_ne_zero_of_one_le_re
    (.inl (inv_ne_one.mpr hchi_ne)) (by simp; linarith)) hLzero

theorem IsPrimitiveNontrivialLFunctionZero.re_lt_one
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0)) :
    rho.re < 1 :=
  LFunction_zero_re_lt_one_of_isPrimitive hrho.1 chi hrho.2.1
    (IsPrimitiveNontrivialLFunctionZero.LFunction_eq_zero hrho)

theorem isPrimitiveNontrivialLFunctionZero_iff
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (rho : ℂ) :
    (1 < q ∧ chi.IsPrimitive ∧
      DirichletCharacter.completedLFunction chi rho = 0) ↔
      1 < q ∧ chi.IsPrimitive ∧
        DirichletCharacter.LFunction chi rho = 0 ∧
          0 < rho.re ∧ rho.re < 1 := by
  constructor
  · intro hrho
    exact ⟨hrho.1, hrho.2.1, (IsPrimitiveNontrivialLFunctionZero.LFunction_eq_zero hrho),
      (IsPrimitiveNontrivialLFunctionZero.re_pos hrho),
      (IsPrimitiveNontrivialLFunctionZero.re_lt_one hrho)⟩
  · rintro ⟨hq, hchi, hL, hre0, hre1⟩
    refine ⟨hq, hchi, ?_⟩
    have hgamma := gammaFactor_ne_zero_of_re_pos chi hre0
    have hquot :
        DirichletCharacter.completedLFunction chi rho /
            DirichletCharacter.gammaFactor chi rho = 0 :=
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi rho
        (.inr (Nat.ne_of_gt hq))).symm.trans hL
    exact (div_eq_zero_iff.mp hquot).resolve_right hgamma

theorem IsPrimitiveNontrivialLFunctionZero.dist_two_add_mul_I_le_six
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (1 < q ∧ chi.IsPrimitive ∧
              DirichletCharacter.completedLFunction chi rho = 0))
    {t : ℝ} (hheight : |rho.im - t| ≤ 1) :
    dist rho ((2 : ℂ) + t * I) ≤ 6 := by
  have hre0 := IsPrimitiveNontrivialLFunctionZero.re_pos hrho
  have hre1 := IsPrimitiveNontrivialLFunctionZero.re_lt_one hrho
  have hre : |rho.re - 2| ≤ (2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hre0, hre1]
  have hn : ‖rho - ((2 : ℂ) + t * I)‖ ≤ |rho.re - 2| + |rho.im - t| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (rho - ((2 : ℂ) + t * I))
  rw [Complex.dist_eq]
  linarith only [hn, hre, hheight]

theorem selectedPrimitiveNontrivialZeros_le_radiusSix_analyticOrder
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (t : ℝ) (Z : ℂ →₀ ℕ)
    (hZ : ∀ rho ∈ Z.support,
      (1 < q ∧ chi.IsPrimitive ∧
        DirichletCharacter.completedLFunction chi rho = 0) ∧
        |rho.im - t| ≤ 1)
    (hmult : ∀ rho : ℂ,
      Z rho ≤ analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho) :
    ∀ rho : ℂ,
      Z rho ≤
        if dist rho ((2 : ℂ) + t * I) ≤ 6 then
          analyticOrderNatAt (DirichletCharacter.LFunction chi) rho
        else 0 := by
  intro rho
  by_cases hzero : Z rho = 0
  · simp [hzero]
  · have hmem : rho ∈ Z.support := Finsupp.mem_support_iff.mpr hzero
    have hdisk : dist rho ((2 : ℂ) + t * I) ≤ 6 :=
      IsPrimitiveNontrivialLFunctionZero.dist_two_add_mul_I_le_six
        (hZ rho hmem).1 (hZ rho hmem).2
    rw [if_pos hdisk]
    exact hmult rho

theorem exists_nat_selectedPrimitiveNontrivialZeros_sum_sub_le_re_logDeriv_LFunction :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
            1 ≤ sigma → sigma ≤ 2 →
              DirichletCharacter.LFunction chi
                  ((sigma : ℂ) + t * I) ≠ 0 →
                (∀ rho ∈ Z.support,
                  (1 < q ∧ chi.IsPrimitive ∧
                    DirichletCharacter.completedLFunction chi rho = 0) ∧
                    |rho.im - t| ≤ 1) →
                  (∀ rho : ℂ,
                    Z rho ≤ analyticOrderNatAt
                      (DirichletCharacter.LFunction chi) rho) →
                    Z.sum (fun rho m =>
                        (m : ℝ) *
                          ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                        16 * ((A : ℝ) *
                          Real.log ((q : ℝ) * (|t| + 2))) / 3 ≤
                      (logDeriv (DirichletCharacter.LFunction chi)
                        ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selected_radiusSix_subdivisor_sum_sub_le_re_logDeriv_LFunction
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi t sigma Z hsigma1 hsigma2 hLs hZ hmult
  exact hselected q hq chi hchi t sigma Z hsigma1 hsigma2 hLs
    (selectedPrimitiveNontrivialZeros_le_radiusSix_analyticOrder
      chi t Z hZ hmult)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem analyticOnNhd_riemannZeta₁ :
    AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
  differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ

theorem analyticOrderAt_riemannZeta₁_ne_top (s : ℂ) :
    analyticOrderAt riemannZeta₁ s ≠ ⊤ := by
  rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
    (fun z => analyticOnNhd_riemannZeta₁ z (mem_univ z))]
  intro hzero
  have hone := congrFun hzero 1
  change riemannZeta₁ 1 = 0 at hone
  rw [riemannZeta₁_one] at hone
  exact one_ne_zero hone

theorem divisor_riemannZeta₁_radiusTwo_apply
    (t : ℝ) (rho : ℂ) :
    MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 2) rho =
      ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
          analyticOrderNatAt riemannZeta₁ rho
        else 0 : ℕ) : ℤ) := by
  by_cases hrho : dist rho ((2 : ℂ) + t * I) ≤ 2
  · rw [if_pos hrho, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (analyticOnNhd_riemannZeta₁.mono
        (Set.subset_univ (closedBall ((2 : ℂ) + t * I) 2)))
      (mem_closedBall.mpr hrho)]
    have hfinite := analyticOrderAt_riemannZeta₁_ne_top rho
    rw [← Nat.cast_analyticOrderNatAt hfinite, ENat.map_coe,
      WithTop.untop₀_coe]
  · rw [if_neg hrho,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
        (by simpa [mem_closedBall] using hrho)]
    norm_cast

theorem finsum_divisor_riemannZeta₁_radiusTwo_eq
    (t : ℝ) (s : ℂ) :
    (∑ᶠ rho : ℂ,
        ((MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 2)) rho : ℂ) / (s - rho)) =
      ∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
            analyticOrderNatAt riemannZeta₁ rho
          else 0 : ℕ) : ℂ) / (s - rho) := by
  apply finsum_congr
  intro rho
  rw [divisor_riemannZeta₁_radiusTwo_apply t rho]
  norm_cast

theorem radiusTwoAnalyticOrder_hasFiniteSupport (t : ℝ) :
    Function.HasFiniteSupport fun rho : ℂ =>
      if dist rho ((2 : ℂ) + t * I) ≤ 2 then
        analyticOrderNatAt riemannZeta₁ rho
      else 0 := by
  have hfinite :
      (MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 2)).support.Finite :=
    (MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + t * I) 2)).finiteSupport
        (isCompact_closedBall _ _)
  apply hfinite.subset
  intro rho hrho
  rw [Function.mem_support] at hrho ⊢
  rw [divisor_riemannZeta₁_radiusTwo_apply t rho]
  exact_mod_cast hrho

theorem riemannZeta₁_zero_re_lt_one
    {rho : ℂ} (hzero : riemannZeta₁ rho = 0) :
    rho.re < 1 := by
  have hrho1 : rho ≠ 1 := by
    intro h
    subst rho
    rw [riemannZeta₁_one] at hzero
    exact one_ne_zero hzero
  have hzeta : riemannZeta rho = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hrho1, hzero, mul_zero]
  by_contra hrho
  exact (riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hrho)) hzeta

theorem exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusTwo_finsum_le :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t : ℝ) (s : ℂ),
        s ∈ closedBall ((2 : ℂ) + t * I) 1 →
          riemannZeta₁ s ≠ 0 →
            ‖logDeriv riemannZeta₁ s -
                ∑ᶠ rho : ℂ,
                  ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
                      analyticOrderNatAt riemannZeta₁ rho
                    else 0 : ℕ) : ℂ) / (s - rho)‖ ≤
              16 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusFourSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t s hs hfs
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let M : ℝ := (A : ℝ) * Real.log T
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hM : 0 ≤ M :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (4 * (1 : ℝ))) :=
    analyticOnNhd_riemannZeta₁.mono
      (Set.subset_univ (closedBall c (4 * (1 : ℝ))))
  have hc1 : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [c] at this
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hc : riemannZeta₁ c ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hc1
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hbound : ∀ z ∈ sphere c (4 * (1 : ℝ)),
      ‖riemannZeta₁ z‖ ≤ Real.exp M * ‖riemannZeta₁ c‖ := by
    intro z hz
    norm_num at hz
    simpa [c, M, T] using
      hgrowth t z (by simpa [c] using hz)
  have hfixed := norm_logDeriv_sub_divisor_finsum_le
    (f := riemannZeta₁) (c := c) (s := s) (R := (1 : ℝ)) (M := M)
    (by norm_num) hM hf hc hbound (by simpa [c] using hs) hfs
  rw [show (2 : ℝ) * 1 = 2 by norm_num,
    finsum_divisor_riemannZeta₁_radiusTwo_eq t s] at hfixed
  simpa [M, T, mul_assoc] using hfixed

theorem neg_logDeriv_riemannZeta_eq_pole_sub_regularized
    (s : ℂ) (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    -logDeriv riemannZeta s =
      (s - 1)⁻¹ - logDeriv riemannZeta₁ s := by
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hzeta1 : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hs1
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  rw [logDeriv_apply, logDeriv_apply,
    deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1,
    riemannZeta_eq_inv_sub_mul hs1]
  field_simp [hsub, hzeta1]
  ring

theorem radiusTwoAnalyticOrder_finsum_re_nonneg
    (t : ℝ) (s : ℂ) (hs : 1 ≤ s.re) :
    0 ≤ (∑ᶠ rho : ℂ,
      ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
          analyticOrderNatAt riemannZeta₁ rho
        else 0 : ℕ) : ℂ) / (s - rho)).re := by
  let m : ℂ → ℕ := fun rho =>
    if dist rho ((2 : ℂ) + t * I) ≤ 2 then
      analyticOrderNatAt riemannZeta₁ rho
    else 0
  have hm : (Function.support m).Finite :=
    radiusTwoAnalyticOrder_hasFiniteSupport t
  have hsupport :
      Function.support (fun rho : ℂ => (m rho : ℂ) / (s - rho)) ⊆
        hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support] at hrho ⊢
    exact fun hmrho => hrho (by simp [hmrho])
  rw [finsum_eq_sum_of_support_subset _ hsupport, Complex.re_sum]
  apply Finset.sum_nonneg
  intro rho _
  by_cases hmrho : m rho = 0
  · simp [hmrho]
  · have hzero : riemannZeta₁ rho = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (by
        dsimp [m] at hmrho
        split at hmrho
        · exact hmrho
        · exact False.elim (hmrho rfl))
    have hrho : rho.re < 1 := riemannZeta₁_zero_re_lt_one hzero
    have hinv : 0 ≤ ((s - rho)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (by simp only [Complex.sub_re]; linarith)
        (Complex.normSq_nonneg _)
    simpa [div_eq_mul_inv] using
      mul_nonneg (show (0 : ℝ) ≤ m rho by positivity) hinv

theorem exists_nat_neg_logDeriv_riemannZeta_re_le_pole_add_log :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → s ≠ 1 →
        (-logDeriv riemannZeta s).re ≤
          ((s - 1)⁻¹).re +
            16 * (A : ℝ) * Real.log (|s.im| + 2) := by
  obtain ⟨A, hA, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusTwo_finsum_le
  refine ⟨A, hA, ?_⟩
  intro s hs1 hs2 hsne
  let t : ℝ := s.im
  let S : ℂ := ∑ᶠ rho : ℂ,
    ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
        analyticOrderNatAt riemannZeta₁ rho
      else 0 : ℕ) : ℂ) / (s - rho)
  let E : ℝ := 16 * (A : ℝ) * Real.log (|t| + 2)
  have hsball : s ∈ closedBall ((2 : ℂ) + t * I) 1 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : s - ((2 : ℂ) + t * I) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [t]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hs1
  have hzeta1 : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hsne
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hnorm : ‖logDeriv riemannZeta₁ s - S‖ ≤ E := by
    simpa [S, E, t] using hfixed t s hsball hzeta1
  have hsum : 0 ≤ S.re := by
    simpa [S] using radiusTwoAnalyticOrder_finsum_re_nonneg t s hs1
  have hswap : ‖S - logDeriv riemannZeta₁ s‖ ≤ E := by
    rw [norm_sub_rev]
    exact hnorm
  have hreal :
      (S - logDeriv riemannZeta₁ s).re ≤
        ‖S - logDeriv riemannZeta₁ s‖ :=
    Complex.re_le_norm _
  have hregular : -(logDeriv riemannZeta₁ s).re ≤ E := by
    rw [Complex.sub_re] at hreal
    linarith
  have hpole := congrArg Complex.re
    (neg_logDeriv_riemannZeta_eq_pole_sub_regularized s hs1 hsne)
  simp only [Complex.sub_re] at hpole
  simpa [E, t] using (show
    (-logDeriv riemannZeta s).re ≤ ((s - 1)⁻¹).re + E by linarith)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

theorem selected_radiusTwo_riemannZeta₁_subdivisor_sum_le_re_analyticOrder_finsum
    (t : ℝ) (s : ℂ) (hs : 1 ≤ s.re) (Z : ℂ →₀ ℕ)
    (hZ : ∀ rho : ℂ,
      Z rho ≤
        if dist rho ((2 : ℂ) + t * I) ≤ 2 then
          analyticOrderNatAt riemannZeta₁ rho
        else 0) :
    Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤
      (∑ᶠ rho : ℂ,
        ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
            analyticOrderNatAt riemannZeta₁ rho
          else 0 : ℕ) : ℂ) / (s - rho)).re := by
  let m : ℂ → ℕ := fun rho =>
    if dist rho ((2 : ℂ) + t * I) ≤ 2 then
      analyticOrderNatAt riemannZeta₁ rho
    else 0
  have hm : (Function.support m).Finite :=
    radiusTwoAnalyticOrder_hasFiniteSupport t
  have hZsupport : Z.support ⊆ hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support]
    intro hmrho
    have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    exact Finsupp.mem_support_iff.mp hrho hZrho
  have hfullSupport :
      Function.support (fun rho : ℂ => (m rho : ℂ) / (s - rho)) ⊆
        hm.toFinset := by
    intro rho hrho
    apply hm.mem_toFinset.mpr
    rw [Function.mem_support] at hrho ⊢
    exact fun hmrho => hrho (by simp [hmrho])
  have hfullSum :
      (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)) =
        ∑ rho ∈ hm.toFinset, (m rho : ℂ) / (s - rho) :=
    finsum_eq_sum_of_support_subset
      (fun rho : ℂ => (m rho : ℂ) / (s - rho)) hfullSupport
  rw [Finsupp.sum_of_support_subset Z hZsupport _ (by simp)]
  change (∑ rho ∈ hm.toFinset,
      (Z rho : ℝ) * ((s - rho)⁻¹).re) ≤
    (∑ᶠ rho : ℂ, (m rho : ℂ) / (s - rho)).re
  rw [hfullSum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro rho _
  by_cases hmrho : m rho = 0
  · have hZrho : Z rho = 0 :=
      Nat.eq_zero_of_le_zero ((hZ rho).trans_eq hmrho)
    simp [hZrho, hmrho]
  · have hzero : riemannZeta₁ rho = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (by
        dsimp [m] at hmrho
        split at hmrho
        · exact hmrho
        · exact False.elim (hmrho rfl))
    have hrho : rho.re < 1 := riemannZeta₁_zero_re_lt_one hzero
    have hinv : 0 ≤ ((s - rho)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg (by simp only [Complex.sub_re]; linarith)
        (Complex.normSq_nonneg _)
    have hcoeff : (Z rho : ℝ) ≤ (m rho : ℝ) := by
      exact_mod_cast hZ rho
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hcoeff hinv

theorem exists_nat_selected_radiusTwo_subdivisor_sum_sub_le_re_logDeriv_riemannZeta₁ :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
        1 ≤ sigma → sigma ≤ 2 →
          riemannZeta₁ ((sigma : ℂ) + t * I) ≠ 0 →
            (∀ rho : ℂ,
              Z rho ≤
                if dist rho ((2 : ℂ) + t * I) ≤ 2 then
                  analyticOrderNatAt riemannZeta₁ rho
                else 0) →
              Z.sum (fun rho m =>
                  (m : ℝ) *
                    ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                  16 * (A : ℝ) * Real.log (|t| + 2) ≤
                (logDeriv riemannZeta₁
                  ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusTwo_finsum_le
  refine ⟨A, hA, ?_⟩
  intro t sigma Z hsigma1 hsigma2 hzs hZ
  let s : ℂ := (sigma : ℂ) + t * I
  let E : ℝ := 16 * (A : ℝ) * Real.log (|t| + 2)
  let S : ℂ := ∑ᶠ rho : ℂ,
    ((if dist rho ((2 : ℂ) + t * I) ≤ 2 then
        analyticOrderNatAt riemannZeta₁ rho
      else 0 : ℕ) : ℂ) / (s - rho)
  have hsball : s ∈ closedBall ((2 : ℂ) + t * I) 1 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : s - ((2 : ℂ) + t * I) = ((sigma - 2 : ℝ) : ℂ) := by
      simp [s]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsre : 1 ≤ s.re := by
    simpa [s] using hsigma1
  have hnorm : ‖logDeriv riemannZeta₁ s - S‖ ≤ E := by
    simpa [S, E, s] using hfixed t s hsball (by simpa [s] using hzs)
  have hselected :
      Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) ≤ S.re := by
    simpa [S] using
      selected_radiusTwo_riemannZeta₁_subdivisor_sum_le_re_analyticOrder_finsum
        t s hsre Z hZ
  have hnormSwap : ‖S - logDeriv riemannZeta₁ s‖ ≤ E := by
    rw [norm_sub_rev]
    exact hnorm
  have hreal :
      (S - logDeriv riemannZeta₁ s).re ≤
        ‖S - logDeriv riemannZeta₁ s‖ :=
    Complex.re_le_norm _
  have hresult :
      Z.sum (fun rho m =>
          (m : ℝ) * (((s - rho)⁻¹).re)) - E ≤
        (logDeriv riemannZeta₁ s).re := by
    rw [Complex.sub_re] at hreal
    linarith
  simpa [s, E] using hresult

theorem exists_nat_selected_radiusTwo_subdivisor_sum_sub_pole_le_re_logDeriv_riemannZeta :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
        1 < sigma → sigma ≤ 2 →
          (∀ rho : ℂ,
            Z rho ≤
              if dist rho ((2 : ℂ) + t * I) ≤ 2 then
                analyticOrderNatAt riemannZeta₁ rho
              else 0) →
            Z.sum (fun rho m =>
                (m : ℝ) *
                  ((((sigma : ℂ) + t * I) - rho)⁻¹).re) -
                ((((sigma : ℂ) + t * I) - 1)⁻¹).re -
                16 * (A : ℝ) * Real.log (|t| + 2) ≤
              (logDeriv riemannZeta
                ((sigma : ℂ) + t * I)).re := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selected_radiusTwo_subdivisor_sum_sub_le_re_logDeriv_riemannZeta₁
  refine ⟨A, hA, ?_⟩
  intro t sigma Z hsigma1 hsigma2 hZ
  let s : ℂ := (sigma : ℂ) + t * I
  have hsre : 1 ≤ s.re := by simp [s]; linarith
  have hsne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hsre
  have hzeta₁ : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hsne
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hlower := hselected t sigma Z hsigma1.le hsigma2 hzeta₁ hZ
  have hpole := congrArg Complex.re
    (neg_logDeriv_riemannZeta_eq_pole_sub_regularized s hsre hsne)
  simp only [Complex.neg_re, Complex.sub_re] at hpole
  simpa [s] using (show
    Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) - ((s - 1)⁻¹).re -
          16 * (A : ℝ) * Real.log (|t| + 2) ≤
        (logDeriv riemannZeta s).re by linarith)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open ArithmeticFunction

theorem norm_neg_logDeriv_LSeries_le_vonMangoldt_tsum
    {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ‖-logDeriv (LSeries (fun n : ℕ => χ n)) s‖ ≤
      ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [logDeriv_apply, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
  let f : ℕ → ℂ :=
    (fun n : ℕ => χ n) * fun n => (vonMangoldt n : ℂ)
  let g : ℕ → ℂ := fun n => (vonMangoldt n : ℂ)
  change ‖LSeries f s‖ ≤ ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ s.re
  have hf : LSeriesSummable f s := by
    simpa [f] using
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)
  have hg : LSeriesSummable g (s.re : ℂ) := by
    simpa [g] using
      (LSeriesSummable_vonMangoldt (s := (s.re : ℂ)) hs)
  have hcoeff (n : ℕ) : ‖f n‖ ≤ ‖g n‖ := by
    simp only [f, g, Pi.mul_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod N))
      (norm_nonneg _)).trans_eq (one_mul _)
  have hterm (n : ℕ) :
      ‖LSeries.term f s n‖ ≤ ‖LSeries.term g (s.re : ℂ) n‖ := by
    calc
      ‖LSeries.term f s n‖ ≤ ‖LSeries.term g s n‖ :=
        LSeries.norm_term_le s (hcoeff n)
      _ = ‖LSeries.term g (s.re : ℂ) n‖ := by
        simp only [LSeries.norm_term_eq, Complex.ofReal_re]
  calc
    ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ :=
      norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' n, ‖LSeries.term g (s.re : ℂ) n‖ :=
      Summable.tsum_le_tsum hterm hf.norm hg.norm
    _ = ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ s.re := by
      apply tsum_congr
      intro n
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, g, Complex.ofReal_re]
        rw [Complex.norm_of_nonneg vonMangoldt_nonneg]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open ArithmeticFunction Set

theorem ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta
    {sigma : ℝ} (hsigma : 1 < sigma) :
    (((∑' n : ℕ,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma) : ℝ) : ℂ) =
      -logDeriv riemannZeta (sigma : ℂ) := by
  rw [logDeriv_apply, ← neg_div,
    ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (sigma : ℂ)) (by simpa using hsigma)]
  rw [LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n) sigma]
    norm_cast

theorem exists_pos_vonMangoldt_tsum_lt_inv_sub_one_add :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma : ℝ, 1 < sigma → sigma < 2 →
      (∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma) <
        (sigma - 1)⁻¹ + C := by
  have hzeta1 {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
      riemannZeta₁ (x : ℂ) ≠ 0 := by
    by_cases h : x = 1
    · subst x
      simp
    · have hx' : 1 < x := lt_of_le_of_ne hx.1 (Ne.symm h)
      intro hz
      have hzeta := riemannZeta_ne_zero_of_one_lt_re
        (s := (x : ℂ)) (by simpa using hx')
      rw [riemannZeta_eq_inv_sub_mul (by exact_mod_cast h), hz, mul_zero] at hzeta
      exact hzeta rfl
  have hcont : ContinuousOn
      (fun x : ℝ =>
        ‖deriv riemannZeta₁ (x : ℂ) / riemannZeta₁ (x : ℂ)‖)
      (Icc (1 : ℝ) 2) :=
    (ContinuousOn.div
      (differentiable_riemannZeta₁.deriv.continuous.comp
        Complex.continuous_ofReal |>.continuousOn)
      (differentiable_riemannZeta₁.continuous.comp
        Complex.continuous_ofReal |>.continuousOn)
      (fun x hx => hzeta1 hx)).norm
  obtain ⟨c, hc⟩ := bddAbove_def.mp
    (IsCompact.bddAbove_image isCompact_Icc hcont)
  let C : ℝ := max c 0 + 1
  have hC : 0 < C := by
    dsimp [C]
    linarith [le_max_right c 0]
  refine ⟨C, hC, ?_⟩
  intro sigma hsigma hsigma_two
  have hsigma_icc : sigma ∈ Icc (1 : ℝ) 2 :=
    ⟨hsigma.le, hsigma_two.le⟩
  have hresidual :
      ‖deriv riemannZeta₁ (sigma : ℂ) /
          riemannZeta₁ (sigma : ℂ)‖ ≤ max c 0 :=
    (hc _ (mem_image_of_mem _ hsigma_icc)).trans (le_max_left _ _)
  have hzeta1_sigma := hzeta1 hsigma_icc
  have hsigma_ne : (sigma : ℂ) ≠ 1 := by
    exact_mod_cast ne_of_gt hsigma
  have hsub_ne : (sigma : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hsigma_ne
  have hzeta_sigma := riemannZeta_ne_zero_of_one_lt_re
    (s := (sigma : ℂ)) (by simpa using hsigma)
  have hlog :
      deriv riemannZeta (sigma : ℂ) / riemannZeta (sigma : ℂ) =
        -((sigma : ℂ) - 1)⁻¹ +
          deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ) := by
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsigma_ne,
      riemannZeta_eq_inv_sub_mul hsigma_ne]
    field_simp
  have hsum_nonneg :
      0 ≤ ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma :=
    tsum_nonneg fun n => div_nonneg vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc
    (∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma) =
        ‖((∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsum_nonneg]
    _ = ‖-logDeriv riemannZeta (sigma : ℂ)‖ := by
      rw [ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta hsigma]
    _ = ‖((sigma : ℂ) - 1)⁻¹ -
          deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ := by
      rw [logDeriv_apply, hlog]
      ring_nf
    _ ≤ ‖((sigma : ℂ) - 1)⁻¹‖ +
          ‖deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ :=
      norm_sub_le _ _
    _ = (sigma - 1)⁻¹ +
          ‖deriv riemannZeta₁ (sigma : ℂ) / riemannZeta₁ (sigma : ℂ)‖ := by
      have hcast : ((sigma : ℂ) - 1)⁻¹ =
          (((sigma - 1)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (sub_pos.mpr hsigma))]
    _ ≤ (sigma - 1)⁻¹ + max c 0 := add_le_add (le_refl _) hresidual
    _ < (sigma - 1)⁻¹ + C := by
      dsimp [C]
      linarith

theorem exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add :
    ∃ C : ℝ, 0 < C ∧ ∀ sigma : ℝ, 1 < sigma → sigma < 2 →
      (-logDeriv riemannZeta (sigma : ℂ)).re < (sigma - 1)⁻¹ + C := by
  rcases exists_pos_vonMangoldt_tsum_lt_inv_sub_one_add with ⟨C, hC, hbound⟩
  refine ⟨C, hC, ?_⟩
  intro sigma hsigma hsigma_two
  rw [← ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta hsigma]
  simpa using hbound sigma hsigma hsigma_two

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open ArithmeticFunction Complex

theorem three_four_one_unit_circle_identity {z : ℂ} (hz : ‖z‖ = 1) :
    3 + 4 * z.re + (z ^ 2).re = 2 * (1 + z.re) ^ 2 := by
  rw [pow_two, Complex.mul_re]
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simpa [pow_two] using h
  nlinarith

theorem three_four_one_unit_circle_nonneg {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  rw [three_four_one_unit_circle_identity hz]
  positivity

theorem re_twist_vonMangoldt_term_eq_phase
    {N n : ℕ} (chi : DirichletCharacter ℂ N) (sigma t : ℝ) :
    (LSeries.term
      ((fun m : ℕ => chi m) * fun m => (vonMangoldt m : ℂ))
      ((sigma : ℂ) + I * t) n).re =
      vonMangoldt n * (n : ℝ) ^ (-sigma) *
        (chi n * (n : ℂ) ^ (-(I * t))).re := by
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn]
  simp only [Pi.mul_apply]
  rw [div_eq_mul_inv, ← Complex.cpow_neg]
  rw [neg_add, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
  ring

theorem three_four_one_character_phase_nonneg
    {N n : ℕ} (chi : DirichletCharacter ℂ N) (hn : n ≠ 0) (t : ℝ) :
    0 ≤ 3 * ((1 : DirichletCharacter ℂ N) n).re +
      4 * (chi n * (n : ℂ) ^ (-(I * t))).re +
      ((chi ^ 2) n * (n : ℂ) ^ (-(I * (2 * t : ℝ)))).re := by
  by_cases hunit : IsUnit (n : ZMod N)
  · let z : ℂ := chi n * (n : ℂ) ^ (-(I * t))
    have hz : ‖z‖ = 1 := by
      dsimp [z]
      rw [norm_mul, ← hunit.unit_spec,
        DirichletCharacter.unit_norm_eq_one chi hunit.unit,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
    have hsquare :
        (chi ^ 2) n * (n : ℂ) ^ (-(I * (2 * t : ℝ))) = z ^ 2 := by
      dsimp [z]
      rw [chi.pow_apply' two_ne_zero]
      rw [show -(I * ((2 * t : ℝ) : ℂ)) = (2 : ℕ) * -(I * t) by
          push_cast
          ring,
        Complex.cpow_nat_mul, mul_pow]
    rw [MulChar.one_apply hunit, hsquare]
    simp only [one_re, mul_one]
    change 0 ≤ 3 + 4 * z.re + (z ^ 2).re
    exact three_four_one_unit_circle_nonneg hz
  · simp [MulChar.map_nonunit, hunit]

theorem summable_vonMangoldt_rpow_mul_character_phase
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    Summable fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-sigma) *
      (chi n * (n : ℂ) ^ (-(I * t))).re := by
  have hs : 1 < ((sigma : ℂ) + I * t).re := by simpa
  refine (Complex.reCLM.summable
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hs)).congr ?_
  intro n
  simpa using re_twist_vonMangoldt_term_eq_phase chi sigma t (n := n)

theorem re_neg_logDeriv_LSeries_eq_phase_tsum
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    (-logDeriv (LSeries (fun n : ℕ => chi n))
      ((sigma : ℂ) + I * t)).re =
      ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-sigma) *
        (chi n * (n : ℂ) ^ (-(I * t))).re := by
  have hs : 1 < ((sigma : ℂ) + I * t).re := by simpa
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hs
  rw [logDeriv_apply, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs]
  rw [LSeries, Complex.re_tsum hsum]
  apply tsum_congr
  intro n
  exact re_twist_vonMangoldt_term_eq_phase chi sigma t

theorem three_four_one_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    0 ≤ 3 * (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re +
      4 * (-logDeriv (LSeries (fun n : ℕ => chi n))
        ((sigma : ℂ) + I * t)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi ^ 2) n))
        ((sigma : ℂ) + I * (2 * t : ℝ))).re := by
  have hzero := re_neg_logDeriv_LSeries_eq_phase_tsum
    (1 : DirichletCharacter ℂ N) hsigma 0
  have hzero' :
      (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re =
        ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((1 : DirichletCharacter ℂ N) n *
            (n : ℂ) ^ (-(I * (0 : ℝ)))).re := by
    simpa using hzero
  rw [hzero', re_neg_logDeriv_LSeries_eq_phase_tsum chi hsigma t,
    re_neg_logDeriv_LSeries_eq_phase_tsum (chi ^ 2) hsigma (2 * t)]
  have hsum0 := summable_vonMangoldt_rpow_mul_character_phase
    (1 : DirichletCharacter ℂ N) hsigma 0
  have hsum1 := summable_vonMangoldt_rpow_mul_character_phase chi hsigma t
  have hsum2 := summable_vonMangoldt_rpow_mul_character_phase
    (chi ^ 2) hsigma (2 * t)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (hsum0.mul_left 3).tsum_add (hsum1.mul_left 4),
    ← ((hsum0.mul_left 3).add (hsum1.mul_left 4)).tsum_add hsum2]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  have hweight : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-sigma) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hphase := three_four_one_character_phase_nonneg chi hn t
  calc
    0 ≤ (vonMangoldt n * (n : ℝ) ^ (-sigma)) *
        (3 * ((1 : DirichletCharacter ℂ N) n).re +
          4 * (chi n * (n : ℂ) ^ (-(I * t))).re +
          ((chi ^ 2) n *
            (n : ℂ) ^ (-(I * (2 * t : ℝ)))).re) :=
      mul_nonneg hweight hphase
    _ = 3 * (vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((1 : DirichletCharacter ℂ N) n * (n : ℂ) ^ (-(I * 0))).re) +
        4 * (vonMangoldt n * (n : ℝ) ^ (-sigma) *
          (chi n * (n : ℂ) ^ (-(I * t))).re) +
        vonMangoldt n * (n : ℝ) ^ (-sigma) *
          ((chi ^ 2) n *
            (n : ℂ) ^ (-(I * (2 * t : ℝ)))).re := by
      simp
      ring

theorem neg_logDeriv_principal_LSeries_re_le_riemannZeta
    {N : ℕ} {sigma : ℝ} (hsigma : 1 < sigma) :
    (-logDeriv (LSeries (fun n : ℕ =>
      (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re ≤
      (-logDeriv riemannZeta (sigma : ℂ)).re := by
  calc
    (-logDeriv (LSeries (fun n : ℕ =>
        (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)).re ≤
        ‖-logDeriv (LSeries (fun n : ℕ =>
          (1 : DirichletCharacter ℂ N) n)) (sigma : ℂ)‖ :=
      Complex.re_le_norm _
    _ ≤ ∑' n : ℕ, vonMangoldt n / (n : ℝ) ^ sigma :=
      norm_neg_logDeriv_LSeries_le_vonMangoldt_tsum
        (1 : DirichletCharacter ℂ N) (by simpa using hsigma)
    _ = (-logDeriv riemannZeta (sigma : ℂ)).re := by
      have h := congrArg Complex.re
        (ofReal_vonMangoldt_tsum_eq_neg_logDeriv_riemannZeta hsigma)
      simpa using h

theorem three_four_one_zeta_neg_logDeriv_LSeries_nonneg
    {N : ℕ} (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (sigma : ℂ)).re +
      4 * (-logDeriv (LSeries (fun n : ℕ => chi n))
        ((sigma : ℂ) + I * t)).re +
      (-logDeriv (LSeries (fun n : ℕ => (chi ^ 2) n))
        ((sigma : ℂ) + I * (2 * t : ℝ))).re := by
  have hpos := three_four_one_neg_logDeriv_LSeries_nonneg chi hsigma t
  have hle := neg_logDeriv_principal_LSeries_re_le_riemannZeta
    (N := N) hsigma
  linarith

theorem neg_logDeriv_LFunction_eq_LSeries
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (DirichletCharacter.LFunction chi) s =
      -logDeriv (LSeries (fun n : ℕ => chi n)) s := by
  rw [logDeriv_apply,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi hs,
    DirichletCharacter.LFunction_eq_LSeries chi hs, ← logDeriv_apply]

theorem three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N) {sigma : ℝ}
    (hsigma : 1 < sigma) (t : ℝ) :
    0 ≤ 3 * (-logDeriv riemannZeta (sigma : ℂ)).re +
      4 * (-logDeriv (DirichletCharacter.LFunction chi)
        ((sigma : ℂ) + I * t)).re +
      (-logDeriv (DirichletCharacter.LFunction (chi ^ 2))
        ((sigma : ℂ) + I * (2 * t : ℝ))).re := by
  rw [neg_logDeriv_LFunction_eq_LSeries chi (by simpa using hsigma),
    neg_logDeriv_LFunction_eq_LSeries (chi ^ 2) (by simpa using hsigma)]
  exact three_four_one_zeta_neg_logDeriv_LSeries_nonneg chi hsigma t

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem two_le_level_height
    {q : ℕ} [NeZero q] (t : ℝ) :
    (2 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast NeZero.pos q
  have ht : (2 : ℝ) ≤ |t| + 2 := by
    linarith [abs_nonneg t]
  simpa using mul_le_mul hq ht (by norm_num : (0 : ℝ) ≤ 2)
    (zero_le_one.trans hq)

theorem doubled_height_scale_le_sq
    {q : ℕ} [NeZero q] (t : ℝ) :
    (q : ℝ) * (|2 * t| + 2) ≤
      ((q : ℝ) * (|t| + 2)) ^ 2 := by
  let Q : ℝ := (q : ℝ) * (|t| + 2)
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hQ2 : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) t
  have hfirst : (q : ℝ) * (|2 * t| + 2) ≤ 2 * Q := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [Q]
    nlinarith
  have hsecond : 2 * Q ≤ Q ^ 2 := by
    have hprod : 0 ≤ Q * (Q - 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact hfirst.trans hsecond

theorem log_doubled_height_le_two_mul_log
    {q : ℕ} [NeZero q] (t : ℝ) :
    Real.log ((q : ℝ) * (|2 * t| + 2)) ≤
      2 * Real.log ((q : ℝ) * (|t| + 2)) := by
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast NeZero.pos q
  have hleftpos : (0 : ℝ) < (q : ℝ) * (|2 * t| + 2) :=
    mul_pos hqpos (by linarith [abs_nonneg (2 * t)])
  calc
    Real.log ((q : ℝ) * (|2 * t| + 2)) ≤
        Real.log (((q : ℝ) * (|t| + 2)) ^ 2) :=
      Real.log_le_log hleftpos (doubled_height_scale_le_sq (q := q) t)
    _ = 2 * Real.log ((q : ℝ) * (|t| + 2)) := by
      rw [Real.log_pow]
      norm_num

theorem mul_sub_one_le_inv_one_add_inv_sub
    {m L beta : ℝ} (hm : 2 ≤ m) (hL : 0 < L)
    (hbeta : 1 - 1 / (m ^ 2 * L) ≤ beta) (hbeta_one : beta < 1) :
    (m - 1) * L ≤ (1 + 1 / (m * L) - beta)⁻¹ := by
  have hm0 : 0 < m := by linarith
  have hdelta : 0 < 1 + 1 / (m * L) - beta := by
    have := one_div_pos.mpr (mul_pos hm0 hL)
    linarith
  have hmul : 0 ≤ (m - 1) * L := mul_nonneg (by linarith) hL.le
  rw [inv_eq_one_div, le_div_iff₀ hdelta]
  calc
    _ ≤ (m - 1) * L * (1 / (m * L) + 1 / (m ^ 2 * L)) := by
      gcongr
      linarith
    _ = 1 - 1 / m ^ 2 := by field_simp [hm0.ne', hL.ne']; ring
    _ ≤ 1 := sub_le_self _ (by positivity)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem riemannZeta_zero_regularized
    {rho : ℂ} (hzero : riemannZeta rho = 0) :
    riemannZeta₁ rho = 0 := by
  have hrho1 : rho ≠ 1 := by
    intro h
    subst rho
    exact riemannZeta_one_ne_zero hzero
  have hfactor := riemannZeta_eq_inv_sub_mul hrho1
  rw [hzero] at hfactor
  exact (mul_eq_zero.mp hfactor.symm).resolve_left
    (inv_ne_zero (sub_ne_zero.mpr hrho1))

theorem analyticOrderAt_riemannZeta₁_ne_top_zeroFree (rho : ℂ) :
    analyticOrderAt riemannZeta₁ rho ≠ ⊤ :=
  analyticOrderAt_riemannZeta₁_ne_top rho

theorem one_le_analyticOrderNatAt_riemannZeta₁_of_zero
    {rho : ℂ} (hzero : riemannZeta₁ rho = 0) :
    1 ≤ analyticOrderNatAt riemannZeta₁ rho := by
  have horder : analyticOrderAt riemannZeta₁ rho ≠ 0 :=
    (differentiable_riemannZeta₁.analyticAt rho).analyticOrderAt_ne_zero.mpr hzero
  have hfinite := analyticOrderAt_riemannZeta₁_ne_top_zeroFree rho
  have hcast : (1 : ℕ∞) ≤ analyticOrderAt riemannZeta₁ rho :=
    Order.one_le_iff_ne_zero.mpr horder
  rw [← Nat.cast_analyticOrderNatAt hfinite] at hcast
  exact_mod_cast hcast

theorem dist_sq_riemannZeta_zero_one
    {rho : ℂ} :
    dist rho 1 ^ 2 = (1 - rho.re) ^ 2 + rho.im ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero]
  ring

theorem re_inv_same_height (sigma : ℝ) (rho : ℂ) :
    (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) =
      (sigma - rho.re)⁻¹ := by
  have heq : (sigma : ℂ) + rho.im * I - rho = (sigma - rho.re : ℝ) := by
    apply Complex.ext <;> simp
  rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem pole_re_le_of_im_ge
    {a gamma delta : ℝ} (ha : 0 ≤ a) (ha_one : a ≤ 1) (hdelta : 0 < delta)
    (hgamma : delta / 2 ≤ |gamma|) :
    (((a : ℂ) + gamma * I)⁻¹).re ≤ 4 / delta ^ 2 := by
  have hsq : delta ^ 2 ≤ 4 * gamma ^ 2 := by
    have := (sq_le_sq₀ (by positivity : 0 ≤ delta / 2) (abs_nonneg gamma)).2 hgamma
    nlinarith [sq_abs gamma]
  have hden : delta ^ 2 / 4 ≤ a ^ 2 + gamma ^ 2 := by nlinarith [sq_nonneg a]
  have hfrac := div_le_div_of_nonneg_left ha (by positivity : 0 < delta ^ 2 / 4) hden
  calc
    _ ≤ a / (delta ^ 2 / 4) := by
      simpa [Complex.inv_re, Complex.normSq_apply, pow_two] using hfrac
    _ ≤ 4 / delta ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ha_one (sq_nonneg delta)]

theorem exists_nat_riemannZeta_zero_re_lt :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ rho : ℂ,
        riemannZeta rho = 0 →
          rho.re <
            1 - 1 / ((M : ℝ) ^ 2 *
              Real.log (|rho.im| + 2)) := by
  obtain ⟨Aselect, hAselect, hselected⟩ :=
    exists_nat_selected_radiusTwo_subdivisor_sum_sub_pole_le_re_logDeriv_riemannZeta
  obtain ⟨Azeta, hAzeta, hzetaBound⟩ :=
    exists_nat_neg_logDeriv_riemannZeta_re_le_pole_add_log
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnear : {s : ℂ | riemannZeta s ≠ 0} ∈ nhds (1 : ℂ) := by
    simpa only [Filter.eventually_iff] using
      riemannZeta_eventually_ne_zero_nhds_one
  obtain ⟨delta, hdelta, hdeltaBall⟩ := Metric.mem_nhds_iff.mp hnear
  let d : ℝ := min delta 1
  have hdpos : 0 < d := lt_min hdelta zero_lt_one
  have hdle_one : d ≤ 1 := min_le_right _ _
  have hdle_delta : d ≤ delta := min_le_left _ _
  let P : ℝ := 4 / d ^ 2
  let E : ℝ := 64 * (Aselect : ℝ) +
    80 * (Azeta : ℝ) + 5 * P / Real.log 2
  let B : ℝ := max 2 (max (2 / (d * Real.log 2)) (4 + E))
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let m : ℝ := M
  have hMtwoReal : (2 : ℝ) < m := by
    dsimp [m]
    exact (show (2 : ℝ) ≤ B from le_max_left _ _).trans_lt hM
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by
      simpa [m] using hMtwoReal.le
    exact_mod_cast hcast
  have hMsmall : 2 / (d * Real.log 2) < m := by
    dsimp [m]
    have hle : 2 / (d * Real.log 2) ≤ B :=
      (le_max_left (2 / (d * Real.log 2)) (4 + E)).trans
        (le_max_right 2 _)
    exact hle.trans_lt hM
  have hMcoef : 4 + E < m := by
    dsimp [m]
    have hle : 4 + E ≤ B :=
      (le_max_right (2 / (d * Real.log 2)) (4 + E)).trans
        (le_max_right 2 _)
    exact hle.trans_lt hM
  refine ⟨M, hMtwo, ?_⟩
  intro rho hzero
  have hregularized : riemannZeta₁ rho = 0 :=
    riemannZeta_zero_regularized hzero
  have hbetaOne : rho.re < 1 :=
    riemannZeta₁_zero_re_lt_one hregularized
  let L : ℝ := Real.log (|rho.im| + 2)
  have hLlog : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg rho.im])
  have hLpos : 0 < L := hlogTwo.trans_le hLlog
  have hdmLogTwo : 2 < d * m * Real.log 2 := by
    have hprodpos : 0 < d * Real.log 2 := mul_pos hdpos hlogTwo
    have hmul := mul_lt_mul_of_pos_right hMsmall hprodpos
    have hcancel :
        (2 / (d * Real.log 2)) * (d * Real.log 2) = 2 := by
      field_simp [ne_of_gt hprodpos]
    rw [hcancel] at hmul
    nlinarith [hmul]
  have hmLogTwo : 1 < m * Real.log 2 := by
    have hnonneg : 0 ≤ m * Real.log 2 := by positivity
    have hle : d * (m * Real.log 2) ≤ 1 * (m * Real.log 2) :=
      mul_le_mul_of_nonneg_right hdle_one hnonneg
    rw [one_mul] at hle
    nlinarith [hdmLogTwo, hle]
  by_cases hsmall : |rho.im| < d / 2
  · have hdist : d ≤ dist rho (1 : ℂ) := by
      by_contra hnot
      have hltD : dist rho (1 : ℂ) < d := lt_of_not_ge hnot
      have hlt : dist rho (1 : ℂ) < delta :=
        hltD.trans_le hdle_delta
      exact (hdeltaBall (by simpa [Metric.mem_ball] using hlt)) hzero
    have hdistNonneg : 0 ≤ dist rho (1 : ℂ) := dist_nonneg
    have hdistSq : d ^ 2 ≤ dist rho (1 : ℂ) ^ 2 :=
      (sq_le_sq₀ (by positivity) hdistNonneg).2 hdist
    have hgap : d / 2 < 1 - rho.re := by
      have himsq : rho.im ^ 2 < (d / 2) ^ 2 := by
        simpa [sq_abs] using
          ((sq_lt_sq₀ (abs_nonneg rho.im) (by positivity)).2 hsmall)
      rw [dist_sq_riemannZeta_zero_one] at hdistSq
      nlinarith
    have hden : 0 < (m : ℝ) ^ 2 * Real.log (|rho.im| + 2) := by
      positivity
    have hrecip :
        1 / (m ^ 2 * Real.log (|rho.im| + 2)) < d / 2 := by
      have hlog : Real.log 2 ≤ Real.log (|rho.im| + 2) := hLlog
      have hmul : 2 < d * (m ^ 2 * Real.log (|rho.im| + 2)) := by
        have hmone : 1 ≤ m := by linarith
        have hmsq : m ≤ m ^ 2 := by nlinarith
        have hml : m * Real.log 2 ≤ m ^ 2 *
            Real.log (|rho.im| + 2) := by
          have hfirst : m * Real.log 2 ≤ m *
              Real.log (|rho.im| + 2) :=
            mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hmone)
          have hsecond : m * Real.log (|rho.im| + 2) ≤
              m ^ 2 * Real.log (|rho.im| + 2) :=
            mul_le_mul_of_nonneg_right hmsq hLpos.le
          exact hfirst.trans hsecond
        have hprod : d * m * Real.log 2 ≤
            d * (m ^ 2 * Real.log (|rho.im| + 2)) := by
          simpa [mul_assoc] using
            (mul_le_mul_of_nonneg_left hml hdpos.le)
        exact hdmLogTwo.trans_le hprod
      have hpos : 0 < d * (m ^ 2 * Real.log (|rho.im| + 2)) := by positivity
      apply (div_lt_iff₀ hden).2
      nlinarith
    have hgap' :
        1 / (m ^ 2 * Real.log (|rho.im| + 2)) < 1 - rho.re :=
      hrecip.trans hgap
    dsimp [m] at hgap'
    linarith
  · have hlarge : d / 2 ≤ |rho.im| := le_of_not_gt hsmall
    let a : ℝ := 1 / (m * L)
    let sigma : ℝ := 1 + a
    have hmpos : 0 < m := by linarith
    have hmLpos : 0 < m * L := mul_pos hmpos hLpos
    have hmLone : 1 < m * L :=
      hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hLlog hmpos.le)
    have haPos : 0 < a := by
      dsimp [a]
      exact one_div_pos.mpr hmLpos
    have haLtOne : a < 1 := by
      dsimp [a]
      rw [one_div]
      exact (inv_lt_one₀ hmLpos).2 hmLone
    have hsigmaOne : 1 < sigma := by
      dsimp [sigma]
      linarith
    have hsigmaTwo : sigma < 2 := by
      dsimp [sigma]
      linarith
    by_contra hcontra
    have hbeta : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
      simpa [m, L] using le_of_not_gt hcontra
    have hreciprocal :
        (m - 1) * L ≤ (sigma - rho.re)⁻¹ := by
      simpa [sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
        (m := m) (L := L) (beta := rho.re) hMtwoReal.le hLpos
          hbeta hbetaOne
    have hmSqLone : 1 < m ^ 2 * L := by
      have hprod : 0 < (m - 1) * (m * L - 1) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    have hbetaPos : 0 < rho.re := by
      have hinv : 1 / (m ^ 2 * L) < 1 := by
        rw [one_div]
        exact (inv_lt_one₀ (by positivity)).2 hmSqLone
      linarith
    let Z : ℂ →₀ ℕ := Finsupp.single rho 1
    have horder : 1 ≤ analyticOrderNatAt riemannZeta₁ rho :=
      one_le_analyticOrderNatAt_riemannZeta₁_of_zero hregularized
    have hdistCenter :
        dist rho ((2 : ℂ) + rho.im * I) ≤ 2 := by
      have heq :
          dist rho ((2 : ℂ) + rho.im * I) = |rho.re - 2| := by
        rw [Complex.dist_eq]
        have hdiff : rho - ((2 : ℂ) + rho.im * I) =
            ((rho.re - 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hdiff, norm_real, Real.norm_eq_abs]
      rw [heq, abs_of_nonpos (by linarith)]
      linarith
    have hZmult :
        ∀ z : ℂ,
          Z z ≤ if dist z ((2 : ℂ) + rho.im * I) ≤ 2 then
            analyticOrderNatAt riemannZeta₁ z else 0 := by
      intro z
      by_cases hz : z = rho
      · subst z
        rw [if_pos hdistCenter]
        simpa [Z] using horder
      · simp [Z, hz]
    have hselectedRaw := hselected rho.im sigma Z
      hsigmaOne hsigmaTwo.le hZmult
    have hZsum :
        Z.sum (fun z n =>
          (n : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          (sigma - rho.re)⁻¹ := by
      calc
        _ = ((1 : ℕ) : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
          dsimp [Z]
          exact Finsupp.sum_single_index (a := rho) (b := 1)
            (h := fun (z : ℂ) (n : ℕ) =>
              (n : ℝ) *
                (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
            (by norm_num)
        _ = (sigma - rho.re)⁻¹ := by
          rw [Nat.cast_one, one_mul, re_inv_same_height]
    let sOne : ℂ := (sigma : ℂ) + rho.im * I
    have hsOneSub : sOne - 1 = (a : ℂ) + rho.im * I := by
      apply Complex.ext <;> simp [sOne, sigma]
    have hpoleOne : ((sOne - 1)⁻¹).re ≤ P := by
      rw [hsOneSub]
      dsimp [P]
      exact pole_re_le_of_im_ge haPos.le haLtOne.le hdpos hlarge
    change Z.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
        ((sOne - 1)⁻¹).re - 16 * (Aselect : ℝ) * L ≤
      (logDeriv riemannZeta sOne).re at hselectedRaw
    rw [hZsum] at hselectedRaw
    have hmiddle :
        (-logDeriv riemannZeta sOne).re ≤
          P - (sigma - rho.re)⁻¹ + 16 * (Aselect : ℝ) * L := by
      simp only [Complex.neg_re]
      linarith
    have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
      have heq : sigma - 1 = (m * L)⁻¹ := by
        dsimp [sigma, a]
        rw [one_div]
        ring
      rw [heq, inv_inv]
    have hrealRaw := hzetaBound (sigma : ℂ)
      (by simpa using hsigmaOne.le) (by simpa using hsigmaTwo.le)
      (by exact_mod_cast ne_of_gt hsigmaOne)
    have hsubSigma : (sigma : ℂ) - 1 = ((sigma - 1 : ℝ) : ℂ) := by
      norm_cast
    rw [hsubSigma, ← Complex.ofReal_inv, Complex.ofReal_re] at hrealRaw
    simp only [Complex.ofReal_im, abs_zero, zero_add] at hrealRaw
    rw [hpoleSigma] at hrealRaw
    have hreal :
        (-logDeriv riemannZeta (sigma : ℂ)).re ≤
          m * L + 16 * (Azeta : ℝ) * L := by
      have herror := mul_le_mul_of_nonneg_left hLlog
        (by positivity : 0 ≤ 16 * (Azeta : ℝ))
      linarith
    let sTwo : ℂ := (sigma : ℂ) + (2 * rho.im : ℝ) * I
    have hsTwoSub : sTwo - 1 = (a : ℂ) + (2 * rho.im : ℝ) * I := by
      apply Complex.ext <;> simp [sTwo, sigma]
    have hlargeTwo : d / 2 ≤ |2 * rho.im| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [abs_nonneg rho.im]
    have hpoleTwo : ((sTwo - 1)⁻¹).re ≤ P := by
      rw [hsTwoSub]
      dsimp [P]
      exact pole_re_le_of_im_ge haPos.le haLtOne.le hdpos hlargeTwo
    have hsTwoNe : sTwo ≠ 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp [sTwo] at hre
      linarith
    have hdoubleRaw := hzetaBound sTwo
      (by simpa [sTwo] using hsigmaOne.le)
      (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
    have hdoubleLog :
        Real.log (|2 * rho.im| + 2) ≤ 2 * L := by
      simpa [L] using
        log_doubled_height_le_two_mul_log (q := 1) rho.im
    have hdouble :
        (-logDeriv riemannZeta sTwo).re ≤
          P + 32 * (Azeta : ℝ) * L := by
      have hsTwoIm : sTwo.im = 2 * rho.im := by simp [sTwo]
      rw [hsTwoIm] at hdoubleRaw
      have herror := mul_le_mul_of_nonneg_left hdoubleLog
        (by positivity : 0 ≤ 16 * (Azeta : ℝ))
      calc
        _ ≤ P + (16 * (Azeta : ℝ)) * (2 * L) :=
          hdoubleRaw.trans (add_le_add hpoleTwo herror)
        _ = _ := by ring
    have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
      (1 : DirichletCharacter ℂ 1) hsigmaOne rho.im
    simp only [DirichletCharacter.LFunction_modOne_eq] at hphase
    have hevalOne :
        (sigma : ℂ) + I * rho.im = sOne := by
      dsimp [sOne]
      ring
    have hevalTwo :
        (sigma : ℂ) + I * (2 * rho.im : ℝ) = sTwo := by
      dsimp [sTwo]
      ring
    rw [hevalOne, hevalTwo] at hphase
    have hupper :
        4 * (sigma - rho.re)⁻¹ ≤
          3 * m * L +
            (64 * (Aselect : ℝ) + 80 * (Azeta : ℝ)) * L + 5 * P := by
      nlinarith only [hphase, hreal, hmiddle, hdouble]
    have hPnonneg : 0 ≤ P := by
      dsimp [P]
      positivity
    have hPabsorb :
        5 * P ≤ (5 * P / Real.log 2) * L := by
      calc
        5 * P = (5 * P / Real.log 2) * Real.log 2 := by
          field_simp [hlogTwo.ne']
        _ ≤ (5 * P / Real.log 2) * L :=
          mul_le_mul_of_nonneg_left hLlog (by positivity)
    have hupperE :
        4 * (sigma - rho.re)⁻¹ ≤ 3 * m * L + E * L := by
      dsimp [E]
      nlinarith only [hupper, hPabsorb]
    have hlower := mul_le_mul_of_nonneg_left hreciprocal
      (by norm_num : (0 : ℝ) ≤ 4)
    have hineq : 4 * ((m - 1) * L) ≤ 3 * m * L + E * L :=
      hlower.trans hupperE
    have hcoef : 0 < m - 4 - E := by
      linarith only [hMcoef]
    have hmargin : 0 < (m - 4 - E) * L := mul_pos hcoef hLpos
    nlinarith only [hineq, hmargin]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

theorem norm_natCast_cpow_neg_lt_one
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hs)

theorem principalEulerFactor_ne_zero_of_re_pos
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 0 < s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have hpow : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm := norm_natCast_cpow_neg_lt_one p hp s hs
  rw [hpow, norm_one] at hnorm
  exact (lt_irrefl 1) hnorm

theorem principalEulerProduct_ne_zero_of_re_pos
    (q : ℕ) (s : ℂ) (hs : 0 < s.re) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact principalEulerFactor_ne_zero_of_re_pos p
    (Nat.prime_of_mem_primeFactors hp) s hs

theorem principal_LFunction_eq_zero_iff_riemannZeta_eq_zero_of_re_pos_of_ne_one
    {q : ℕ} [NeZero q] {rho : ℂ}
    (hrho : 0 < rho.re) (hrho_one : rho ≠ 1) :
    DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q) rho = 0 ↔
      riemannZeta rho = 0 := by
  have hproduct :
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-rho))) ≠ 0 :=
    principalEulerProduct_ne_zero_of_re_pos q rho hrho
  change DirichletCharacter.LFunctionTrivChar q rho = 0 ↔ _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hrho_one,
    mul_eq_zero]
  simp only [hproduct, false_or]

theorem exists_nat_principal_LFunction_openStrip_zero_re_lt :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q] (rho : ℂ),
        0 < rho.re → rho.re < 1 →
          DirichletCharacter.LFunction
              (1 : DirichletCharacter ℂ q) rho = 0 →
            rho.re <
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log (|rho.im| + 2)) := by
  obtain ⟨M, hM, hzeta⟩ := exists_nat_riemannZeta_zero_re_lt
  refine ⟨M, hM, ?_⟩
  intro q _ rho hrho0 hrho1 hzero
  have hrho_one : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith
  exact hzeta rho
    ((principal_LFunction_eq_zero_iff_riemannZeta_eq_zero_of_re_pos_of_ne_one
      hrho0 hrho_one).mp hzero)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero

theorem gammaFactor_ne_zero_of_im_ne_zero
    {q : ℕ} (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (him : rho.im ≠ 0) :
    DirichletCharacter.gammaFactor chi rho ≠ 0 := by
  rcases chi.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
    intro n hn
    have himEq := congrArg Complex.im hn
    norm_num at himEq
    exact him himEq
  · rw [hodd.gammaFactor_def, ne_eq, Gammaℝ_eq_zero_iff, not_exists]
    intro n hn
    have himEq := congrArg Complex.im hn
    norm_num at himEq
    exact him himEq

theorem primitive_LFunction_zero_re_pos_of_im_ne_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (him : rho.im ≠ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    0 < rho.re := by
  by_contra hre
  have hre0 : rho.re ≤ 0 := le_of_not_gt hre
  have hrho0 : rho ≠ 0 := by
    intro hrho
    apply him
    rw [hrho]
    rfl
  have hrho1 : rho ≠ 1 := by
    intro hrho
    apply him
    rw [hrho]
    rfl
  have hgamma : DirichletCharacter.gammaFactor chi rho ≠ 0 :=
    gammaFactor_ne_zero_of_im_ne_zero chi him
  have hcompleted :
      DirichletCharacter.completedLFunction chi rho = 0 := by
    have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
      chi rho (.inl hrho0)
    rw [hzero] at hquot
    exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma
  have hfun := hchi.completedLFunction_one_sub (1 - rho)
  have hbase : (q : ℂ) ^ ((1 - rho) - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hchi]
    exact one_ne_zero
  have hreflectedCompleted :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
    rw [show 1 - (1 - rho) = rho by ring, hcompleted] at hfun
    exact (mul_eq_zero.mp hfun.symm).resolve_left (mul_ne_zero hbase hroot)
  have hreflectedL :
      DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
      (1 - rho) (.inl (sub_ne_zero.mpr (Ne.symm hrho1))),
      hreflectedCompleted, zero_div]
  have hreflectedGuard : chi⁻¹ ≠ 1 ∨ (1 - rho) ≠ 1 := by
    refine .inr ?_
    intro h
    apply hrho0
    linear_combination -h
  exact (chi⁻¹).LFunction_ne_zero_of_one_le_re hreflectedGuard
    (by simp; linarith) hreflectedL

theorem LFunction_zero_re_lt_one_of_im_ne_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (him : rho.im ≠ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    rho.re < 1 := by
  by_contra hre
  have hguard : chi ≠ 1 ∨ rho ≠ 1 := by
    refine .inr ?_
    intro hrho
    apply him
    rw [hrho]
    rfl
  exact chi.LFunction_ne_zero_of_one_le_re hguard (le_of_not_gt hre) hzero

theorem isPrimitiveNontrivialLFunctionZero_of_nonreal_zero
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (him : rho.im ≠ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    (1 < q ∧ chi.IsPrimitive ∧
      DirichletCharacter.completedLFunction chi rho = 0) := by
  refine ⟨hq, hchi, ?_⟩
  have hgamma : DirichletCharacter.gammaFactor chi rho ≠ 0 :=
    gammaFactor_ne_zero_of_im_ne_zero chi him
  have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
    chi rho (.inr (Nat.ne_of_gt hq))
  rw [hzero] at hquot
  exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma

theorem mem_support_divisor_riemannZetaOne_of_zero
    {U : Set ℂ} {rho : ℂ} (hrhoU : rho ∈ U)
    (hzero : riemannZeta₁ rho = 0) :
    rho ∈ (MeromorphicOn.divisor riemannZeta₁ U).support := by
  have hA : AnalyticOnNhd ℂ riemannZeta₁ U :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have htop : analyticOrderAt riemannZeta₁ rho ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero rho
      (fun z => differentiable_riemannZeta₁.analyticAt z)]
    intro hzeroFunction
    have hone := congrFun hzeroFunction 1
    rw [riemannZeta₁_one] at hone
    exact one_ne_zero hone
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply hA hrhoU]
  lift analyticOrderAt riemannZeta₁ rho to ℕ using htop with n hn
  simp only [ENat.map_coe, WithTop.untop₀_coe]
  have horder : analyticOrderAt riemannZeta₁ rho ≠ 0 :=
    (differentiable_riemannZeta₁.analyticAt rho
      |>.analyticOrderAt_ne_zero).mpr hzero
  rw [← hn] at horder
  exact_mod_cast horder

theorem riemannZetaOne_eq_zero_of_riemannZeta_eq_zero
    {rho : ℂ} (hzero : riemannZeta rho = 0) :
    riemannZeta₁ rho = 0 :=
  riemannZeta_zero_regularized hzero

theorem mem_closedBall_three_of_openStrip_of_localHeight
    {rho : ℂ} {t : ℝ}
    (hre0 : 0 < rho.re) (hre1 : rho.re < 1)
    (hheight : |rho.im - t| ≤ 1) :
    rho ∈ closedBall ((2 : ℂ) + t * I) 3 := by
  have hre : |rho.re - 2| ≤ (2 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hre0, hre1]
  have hn : ‖rho - ((2 : ℂ) + t * I)‖ ≤ |rho.re - 2| + |rho.im - t| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (rho - ((2 : ℂ) + t * I))
  apply Metric.mem_closedBall.mpr
  rw [Complex.dist_eq]
  linarith only [hn, hre, hheight]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero
attribute [local instance] inducingEulerProductConductorNeZero
attribute [local instance] characterDecidableEq

theorem im_mem_dirichletLocalBadOrdinates_of_LFunction_eq_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {rho : ℂ} (t : ℝ)
    (hguard : rho ≠ 1 ∨ chi ≠ 1)
    (hzero : DirichletCharacter.LFunction chi rho = 0)
    (him : rho.im ≠ 0) (hheight : |rho.im - t| ≤ 1) :
    rho.im ∈ ((if (chi) = 1 then
                 Complex.im ''
                   (MeromorphicOn.divisor riemannZeta₁
                     (closedBall ((2 : ℂ) + (t) * I) 3)).support
               else
                 Complex.im ''
                   (MeromorphicOn.divisor
                     (DirichletCharacter.LFunction (chi).primitiveCharacter)
                     (closedBall ((2 : ℂ) + (t) * I) 6)).support) ∪
                ({pntOrdinate |
                   inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                     |pntOrdinate - (t)| ≤ 1})) := by
  have hzeroOriginal := hzero
  rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
    hguard.symm] at hzero
  rcases mul_eq_zero.mp hzero with hbase | hproduct
  · apply Set.mem_union_left
    split_ifs with hchi
    · subst chi
      refine ⟨rho, ?_, rfl⟩
      have hre0 := primitive_LFunction_zero_re_pos_of_im_ne_zero
        (1 : DirichletCharacter ℂ q).primitiveCharacter
          (1 : DirichletCharacter ℂ q).primitiveCharacter_isPrimitive him hbase
      have hre1 := LFunction_zero_re_lt_one_of_im_ne_zero
        (1 : DirichletCharacter ℂ q).primitiveCharacter him hbase
      apply mem_support_divisor_riemannZetaOne_of_zero
        (mem_closedBall_three_of_openStrip_of_localHeight hre0 hre1 hheight)
      apply riemannZetaOne_eq_zero_of_riemannZeta_eq_zero
      exact (principal_LFunction_eq_zero_iff_riemannZeta_eq_zero_of_re_pos_of_ne_one
        hre0 (by
          intro hrho
          apply him
          rw [hrho]
          rfl)).mp hzeroOriginal
    · refine ⟨rho, ?_, rfl⟩
      have hprimitiveNe : chi.primitiveCharacter ≠ 1 := by
        intro hp
        apply hchi
        rw [← chi.changeLevel_primitiveCharacter, hp]
        exact DirichletCharacter.changeLevel_one chi.conductor_dvd_level
      have hd : 1 < chi.conductor := by
        have hd0 := chi.conductor_ne_zero
        have hd1 : chi.conductor ≠ 1 := by
          intro hd
          exact hchi (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd)
        omega
      have hnontrivial :=
        isPrimitiveNontrivialLFunctionZero_of_nonreal_zero
          hd chi.primitiveCharacter chi.primitiveCharacter_isPrimitive him hbase
      apply (mem_support_divisor_LFunction_iff hprimitiveNe ?_).2 hbase
      exact mem_closedBall.mpr
        (IsPrimitiveNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hnontrivial hheight)
  · apply Set.mem_union_right
    refine ⟨?_, hheight⟩
    have hre := re_eq_zero_of_inducingEulerProduct_eq_zero chi hproduct
    have hrho : rho = (rho.im : ℂ) * I := by
      apply Complex.ext
      · simp [hre]
      · simp
    rw [hrho] at hproduct
    exact hproduct

theorem guardedLFunctionZero_twoSidedBadHeights_coverage
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 2 ≤ T) {rho : ℂ}
    (hguard : rho ≠ 1 ∨ chi ≠ 1)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    (|rho.im - (T + 1 / 2)| ≤ 1 →
      rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                ((if (chi) = 1 then
                    Complex.im ''
                      (MeromorphicOn.divisor riemannZeta₁
                        (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                  else
                    Complex.im ''
                      (MeromorphicOn.divisor
                        (DirichletCharacter.LFunction (chi).primitiveCharacter)
                        (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                   ({pntOrdinate |
                      inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                        |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                  (fun pntOrdinate : ℝ => -pntOrdinate) ''
                    ((if (chi) = 1 then
                        Complex.im ''
                          (MeromorphicOn.divisor riemannZeta₁
                            (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                      else
                        Complex.im ''
                          (MeromorphicOn.divisor
                            (DirichletCharacter.LFunction (chi).primitiveCharacter)
                            (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                       ({pntOrdinate |
                          inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                            |pntOrdinate - (-pntMidpoint)| ≤ 1})))) ∧
    (|rho.im + (T + 1 / 2)| ≤ 1 →
      -rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                 ((if (chi) = 1 then
                     Complex.im ''
                       (MeromorphicOn.divisor riemannZeta₁
                         (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                   else
                     Complex.im ''
                       (MeromorphicOn.divisor
                         (DirichletCharacter.LFunction (chi).primitiveCharacter)
                         (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                    ({pntOrdinate |
                       inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                         |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                   (fun pntOrdinate : ℝ => -pntOrdinate) ''
                     ((if (chi) = 1 then
                         Complex.im ''
                           (MeromorphicOn.divisor riemannZeta₁
                             (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                       else
                         Complex.im ''
                           (MeromorphicOn.divisor
                             (DirichletCharacter.LFunction (chi).primitiveCharacter)
                             (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                        ({pntOrdinate |
                           inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                             |pntOrdinate - (-pntMidpoint)| ≤ 1})))) := by
  constructor
  · intro hheight
    have him : rho.im ≠ 0 := by
      intro him
      rw [him, zero_sub, abs_neg,
        abs_of_nonneg (by linarith [hT])] at hheight
      linarith [hT]
    apply Set.mem_union_left
    exact im_mem_dirichletLocalBadOrdinates_of_LFunction_eq_zero
      chi (T + 1 / 2) hguard hzero him hheight
  · intro hheight
    have him : rho.im ≠ 0 := by
      intro him
      rw [him, zero_add, abs_of_nonneg (by linarith [hT])] at hheight
      linarith [hT]
    apply Set.mem_union_right
    refine ⟨rho.im, ?_, rfl⟩
    have hwindow : |rho.im - (-(T + 1 / 2))| ≤ 1 := by
      simpa only [sub_neg_eq_add] using hheight
    have h :=
      im_mem_dirichletLocalBadOrdinates_of_LFunction_eq_zero
        chi (-(T + 1 / 2)) hguard hzero him hwindow
    rw [Complex.ofReal_neg] at h
    exact h

theorem exists_nat_guardedLFunctionZero_twoSided_clearance :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (T : ℝ),
          2 ≤ T →
            ∃ T' : ℝ, T' ∈ Icc T (T + 1) ∧
              ∀ rho : ℂ,
                (rho ≠ 1 ∨ chi ≠ 1) →
                  DirichletCharacter.LFunction chi rho = 0 →
                    (1 / ((C : ℝ) *
                        Real.log ((q : ℝ) * (T + 2))) ≤
                      |T' - rho.im|) ∧
                    (1 / ((C : ℝ) *
                        Real.log ((q : ℝ) * (T + 2))) ≤
                      |T' + rho.im|) := by
  obtain ⟨C, hC, hselect⟩ :=
    exists_nat_dirichletTwoSidedBadHeights_clearance
  refine ⟨C, hC, ?_⟩
  intro q _ chi T hT
  obtain ⟨T', hT', hclear⟩ := hselect q chi T hT
  refine ⟨T', hT', ?_⟩
  let L := Real.log ((q : ℝ) * (T + 2))
  let delta := 1 / ((C : ℝ) * L)
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  have hLone : (1 : ℝ) ≤ L := by
    have hlogScale : Real.log 4 ≤ L := by
      dsimp [L]
      exact Real.log_le_log (by norm_num) hscale
    exact hlogFour.le.trans hlogScale
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hden : (2 : ℝ) ≤ (C : ℝ) * L := by
    nlinarith [mul_le_mul hCreal hLone (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ C)]
  have hdeltaHalf : delta ≤ 1 / 2 := by
    dsimp [delta]
    exact one_div_le_one_div_of_le (by norm_num) hden
  intro rho hguard hzero
  constructor
  · by_contra hdistance
    have hlt : |T' - rho.im| < delta := lt_of_not_ge hdistance
    have hmid : |T' - (T + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hT'.1, hT'.2]
    have hheight : |rho.im - (T + 1 / 2)| ≤ 1 := by
      have htri : |rho.im - (T + 1 / 2)| ≤
          |rho.im - T'| + |T' - (T + 1 / 2)| := by
        calc
          |rho.im - (T + 1 / 2)| =
              |(rho.im - T') + (T' - (T + 1 / 2))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hlt' : |rho.im - T'| < 1 / 2 := by
        have := hlt.trans_le hdeltaHalf
        simpa only [abs_sub_comm] using this
      linarith
    have hbad : rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                          ((if (chi) = 1 then
                              Complex.im ''
                                (MeromorphicOn.divisor riemannZeta₁
                                  (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                            else
                              Complex.im ''
                                (MeromorphicOn.divisor
                                  (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                  (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                             ({pntOrdinate |
                                inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                  |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                            (fun pntOrdinate : ℝ => -pntOrdinate) ''
                              ((if (chi) = 1 then
                                  Complex.im ''
                                    (MeromorphicOn.divisor riemannZeta₁
                                      (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                                else
                                  Complex.im ''
                                    (MeromorphicOn.divisor
                                      (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                      (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                                 ({pntOrdinate |
                                    inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                      |pntOrdinate - (-pntMidpoint)| ≤ 1}))) :=
      (guardedLFunctionZero_twoSidedBadHeights_coverage
        chi T hT hguard hzero).1 hheight
    exact (not_lt_of_ge (by simpa [delta, L] using hclear rho.im hbad)) hlt
  · by_contra hdistance
    have hlt : |T' + rho.im| < delta := lt_of_not_ge hdistance
    have hmid : |(T + 1 / 2) - T'| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hT'.1, hT'.2]
    have hheight : |rho.im + (T + 1 / 2)| ≤ 1 := by
      have htri : |rho.im + (T + 1 / 2)| ≤
          |rho.im + T'| + |(T + 1 / 2) - T'| := by
        calc
          |rho.im + (T + 1 / 2)| =
              |(rho.im + T') + ((T + 1 / 2) - T')| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hlt' : |rho.im + T'| < 1 / 2 := by
        have := hlt.trans_le hdeltaHalf
        simpa only [add_comm] using this
      linarith
    have hbad : -rho.im ∈ (let pntMidpoint := (T) + 1 / 2
                           ((if (chi) = 1 then
                               Complex.im ''
                                 (MeromorphicOn.divisor riemannZeta₁
                                   (closedBall ((2 : ℂ) + pntMidpoint * I) 3)).support
                             else
                               Complex.im ''
                                 (MeromorphicOn.divisor
                                   (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                   (closedBall ((2 : ℂ) + pntMidpoint * I) 6)).support) ∪
                              ({pntOrdinate |
                                 inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                   |pntOrdinate - pntMidpoint| ≤ 1})) ∪
                             (fun pntOrdinate : ℝ => -pntOrdinate) ''
                               ((if (chi) = 1 then
                                   Complex.im ''
                                     (MeromorphicOn.divisor riemannZeta₁
                                       (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 3)).support
                                 else
                                   Complex.im ''
                                     (MeromorphicOn.divisor
                                       (DirichletCharacter.LFunction (chi).primitiveCharacter)
                                       (closedBall ((2 : ℂ) + (-pntMidpoint) * I) 6)).support) ∪
                                  ({pntOrdinate |
                                     inducingEulerProduct (chi) ((pntOrdinate : ℂ) * I) = 0 ∧
                                       |pntOrdinate - (-pntMidpoint)| ≤ 1}))) :=
      (guardedLFunctionZero_twoSidedBadHeights_coverage
        chi T hT hguard hzero).2 hheight
    exact (not_lt_of_ge (by
      simpa only [sub_neg_eq_add, delta, L] using hclear (-rho.im) hbad)) hlt

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem
    dirichletExplicitFormulaCandidateSingularities_subset_interior_of_clearance
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x T U : ℝ} (N C : ℕ)
    (hx : 1 < x) (hT : 2 ≤ T) (hU : U ∈ Set.Icc T (T + 1))
    (hC : 2 ≤ C)
    (hclear : ∀ rho : ℂ,
      (rho ≠ 1 ∨ chi ≠ 1) →
        DirichletCharacter.LFunction chi rho = 0 →
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
              |U - rho.im|) ∧
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
              |U + rho.im|)) :
    ({pntCandidate |
      pntCandidate ∈ Complex.Rectangle
        ((((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) - U * Complex.I))
        ((((1 + 1 / Real.log x : ℝ) : ℂ) + U * Complex.I)) ∧
       (((chi) = 1 ∧ pntCandidate = 1) ∨
         ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
           DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
      interior (Complex.Rectangle
        (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) - U * Complex.I)
        (((1 + 1 / Real.log x : ℝ) : ℂ) + U * Complex.I)) := by
  have hUpos : 0 < U := by linarith [hT, hU.1]
  have himEdges : -U ≤ U := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hreEdges : -(N : ℝ) - 1 / 2 ≤ 1 + 1 / Real.log x := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith [one_div_pos.mpr hlogx]
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (1 : ℝ) < (q : ℝ) * (T + 2) := by
    have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) hq0]
  have hlogScale : 0 < Real.log ((q : ℝ) * (T + 2)) :=
    Real.log_pos hscale
  have hCreal : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hdelta :
      0 < 1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) :=
    one_div_pos.mpr (mul_pos hCreal hlogScale)
  intro rho hrho
  rw [mem_dirichletExplicitFormulaCandidateSingularities_iff] at hrho
  have hrect := hrho.1
  rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
  norm_num at hrect
  have hreEdges' : -(N : ℝ) - 1 / 2 ≤ 1 + (Real.log x)⁻¹ := by
    simpa only [one_div] using hreEdges
  rw [uIcc_of_le hreEdges', uIcc_of_le himEdges] at hrect
  have hrealNe : rho.re ≠ -(N : ℝ) - 1 / 2 ∧
      rho.re ≠ 1 + 1 / Real.log x := by
    rcases hrho.2 with hpole | hzero
    · rcases hpole with ⟨_, rfl⟩
      constructor
      · have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        norm_num
        linarith
      · intro h
        have hinv : 0 < 1 / Real.log x := one_div_pos.mpr hlogx
        change (1 : ℝ) = 1 + 1 / Real.log x at h
        linarith
    · have hvert := LFunction_ne_zero_on_dirichletExplicitFormulaVerticalEdges
          chi x hx N rho.im
      constructor
      · intro hre
        apply hvert.1
        have hrhoEq :
            (((-(N : ℝ) - 1 / 2 : ℝ) : ℂ) + rho.im * I) = rho := by
          apply Complex.ext
          · simpa using hre.symm
          · simp
        rw [hrhoEq]
        exact hzero.2
      · intro hre
        apply hvert.2
        have hrhoEq :
            (((1 + 1 / Real.log x : ℝ) : ℂ) + rho.im * I) = rho := by
          apply Complex.ext
          · simpa using hre.symm
          · simp
        rw [hrhoEq]
        exact hzero.2
  have himNe : rho.im ≠ -U ∧ rho.im ≠ U := by
    rcases hrho.2 with hpole | hzero
    · rcases hpole with ⟨_, rfl⟩
      constructor <;> norm_num <;> linarith
    · have hc := hclear rho hzero.1 hzero.2
      constructor
      · intro him
        rw [him, add_neg_cancel, abs_zero] at hc
        linarith [hc.2]
      · intro him
        rw [him, sub_self, abs_zero] at hc
        linarith [hc.1]
  have hright : rho.re ≤ 1 + 1 / Real.log x := by
    simpa only [one_div] using hrect.1.2
  have hcoordinates :
      rho.re ∈ Ioo (-(N : ℝ) - 1 / 2) (1 + 1 / Real.log x) ∧
        rho.im ∈ Ioo (-U) U :=
    ⟨⟨lt_of_le_of_ne hrect.1.1 hrealNe.1.symm,
        lt_of_le_of_ne hright hrealNe.2⟩,
      ⟨lt_of_le_of_ne hrect.2.1 himNe.1.symm,
        lt_of_le_of_ne hrect.2.2 himNe.2⟩⟩
  rw [Complex.Rectangle, Complex.interior_reProdIm]
  norm_num
  rw [uIcc_of_le hreEdges', uIcc_of_le himEdges,
    interior_Icc, interior_Icc, Complex.mem_reProdIm]
  simpa only [one_div] using hcoordinates

theorem norm_finsum_intCast_div_sub_le
    (D : ℂ → ℤ) (hfinite : D.support.Finite) (hnonneg : 0 ≤ D)
    {s : ℂ} {delta : ℝ} (hdelta : 0 < delta)
    (hsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖) :
    ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := by
  classical
  have hsupp : Function.support (fun rho : ℂ => (D rho : ℂ) / (s - rho)) ⊆
      hfinite.toFinset := by
    intro rho h
    apply hfinite.mem_toFinset.mpr
    exact fun hzero => (div_ne_zero_iff.mp h).1 (by simp [hzero])
  rw [finsum_eq_sum_of_support_subset _ hsupp, finsum_eq_sum D hfinite,
    Int.cast_sum, Finset.sum_div]
  refine norm_sum_le_of_le _ fun rho hrho => ?_
  have hD : (0 : ℝ) ≤ D rho := by exact_mod_cast hnonneg rho
  rw [norm_div, Complex.norm_intCast, abs_of_nonneg hD]
  exact div_le_div_of_nonneg_left hD hdelta (hsep rho (hfinite.mem_toFinset.mp hrho))

end PrimeGap186
