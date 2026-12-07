/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.DirichletContourResidues

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] PrimeGap186.shallowMainTermCorrectionDecidable

noncomputable def dirichletExplicitFormulaMainZeroTerms
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x T : ℝ) : ℂ :=
  (if chi = 1 then (x : ℂ) else 0) -
    dirichletNontrivialZeroKernelSum chi x T

noncomputable def dirichletExplicitFormulaShallowMainTermCorrection
    {q : ℕ} (chi : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  if chi = 1 then -1
  else if chi.Even then -(Real.log x : ℂ) else 0

noncomputable def dirichletExplicitFormulaErrorScale
    (x : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  x * Real.log (x * (q : ℝ)) ^ 2 / T

theorem
    sum_shallowCandidateContribution_eq_mainZeroTerms_add_correction_of_isPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
    (∑ rho ∈
        dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x T,
      dirichletExplicitFormulaCandidateContribution chi x rho) =
      dirichletExplicitFormulaMainZeroTerms chi x T +
        dirichletExplicitFormulaShallowMainTermCorrection chi x := by
  rw [sum_dirichletExplicitFormulaShallowCandidateContribution_eq_of_isPrimitive
    chi hchi x T hx]
  classical
  by_cases hchiOne : chi = 1
  · simp [dirichletExplicitFormulaMainZeroTerms,
      dirichletExplicitFormulaShallowMainTermCorrection, hchiOne]
    ring
  · by_cases heven : chi.Even
    · simp [dirichletExplicitFormulaMainZeroTerms,
        dirichletExplicitFormulaShallowMainTermCorrection, hchiOne, heven]
      ring
    · simp [dirichletExplicitFormulaMainZeroTerms,
        dirichletExplicitFormulaShallowMainTermCorrection, hchiOne, heven]

theorem norm_dirichletExplicitFormulaShallowMainTermCorrection_eq
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 1 < x) :
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ =
      if chi = 1 then 1 else if chi.Even then Real.log x else 0 := by
  classical
  have hlog : 0 < Real.log x := Real.log_pos hx
  by_cases hchiOne : chi = 1
  · simp [dirichletExplicitFormulaShallowMainTermCorrection, hchiOne]
  · by_cases heven : chi.Even
    · simp [dirichletExplicitFormulaShallowMainTermCorrection,
        hchiOne, heven, Complex.norm_real, abs_of_pos hlog]
    · simp [dirichletExplicitFormulaShallowMainTermCorrection,
        hchiOne, heven]

theorem norm_dirichletExplicitFormulaShallowMainTermCorrection_le_two_mul_log
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) :
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ ≤
      2 * Real.log x := by
  have hxone : 1 < x := lt_of_lt_of_le one_lt_two hx
  rw [norm_dirichletExplicitFormulaShallowMainTermCorrection_eq chi hxone]
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hlogmono : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hone : (1 : ℝ) ≤ 2 * Real.log x := by linarith
  have hlog : 0 ≤ Real.log x := (Real.log_pos hxone).le
  classical
  by_cases hchiOne : chi = 1
  · simp [hchiOne, hone]
  · by_cases heven : chi.Even
    · simp only [if_neg hchiOne, if_pos heven]
      linarith
    · simp [hchiOne, heven, hlog]

theorem
    norm_dirichletExplicitFormulaShallowMainTermCorrection_le_four_mul_errorScale
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x T : ℝ} (hT : 2 ≤ T) (hTx : T ≤ x) :
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ ≤
      4 * dirichletExplicitFormulaErrorScale x q T := by
  have hx : 2 ≤ x := hT.trans hTx
  have hxpos : 0 < x := zero_lt_two.trans_le hx
  have hTpos : 0 < T := zero_lt_two.trans_le hT
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hxqx : x ≤ x * (q : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hq hxpos.le
  have hlogxProduct : Real.log x ≤ Real.log (x * (q : ℝ)) :=
    Real.log_le_log hxpos hxqx
  have hlogProductHalf : (1 / 2 : ℝ) ≤
      Real.log (x * (q : ℝ)) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos
        (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlogTwoX : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    linarith
  have hxT : 1 ≤ x / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  have hlogxLeSquare :
      2 * Real.log x ≤ 4 * Real.log (x * (q : ℝ)) ^ 2 := by
    have hlinear : 2 * Real.log x ≤
        2 * Real.log (x * (q : ℝ)) := by linarith
    have hsquare : 2 * Real.log (x * (q : ℝ)) ≤
        4 * Real.log (x * (q : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (x * (q : ℝ)) - 1 / 2)]
    exact hlinear.trans hsquare
  calc
    ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ ≤
        2 * Real.log x :=
      norm_dirichletExplicitFormulaShallowMainTermCorrection_le_two_mul_log
        chi hx
    _ ≤ 4 * Real.log (x * (q : ℝ)) ^ 2 := hlogxLeSquare
    _ ≤ 4 * dirichletExplicitFormulaErrorScale x q T := by
      rw [dirichletExplicitFormulaErrorScale, div_eq_mul_inv, mul_assoc]
      have hratio : 1 ≤ x * T⁻¹ := by
        simpa [div_eq_mul_inv] using hxT
      nlinarith [sq_nonneg (Real.log (x * (q : ℝ)))]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped Interval

theorem norm_dirichletExplicitFormulaKernel_horizontal_le
    {x sigma t T : ℝ} (hx : 0 < x) (hT : 0 < T) (ht : T ≤ |t|) :
    ‖dirichletExplicitFormulaKernel x
        ((sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (x ^ sigma + 1) / T := by
  let s : ℂ := (sigma : ℂ) + (t : ℂ) * Complex.I
  have hTnorm : T ≤ ‖s‖ := by
    calc
      T ≤ |t| := ht
      _ = |s.im| := by simp [s]
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hs : s ≠ 0 := by
    intro hs
    rw [hs, norm_zero] at hTnorm
    linarith
  rw [show (sigma : ℂ) + (t : ℂ) * Complex.I = s by rfl,
    dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hx hs,
    Complex.norm_div]
  have hnum : ‖(x : ℂ) ^ s - 1‖ ≤ x ^ sigma + 1 := by
    calc
      ‖(x : ℂ) ^ s - 1‖ ≤ ‖(x : ℂ) ^ s‖ + ‖1‖ := norm_sub_le _ _
      _ = x ^ sigma + 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
        simp [s]
  calc
    ‖(x : ℂ) ^ s - 1‖ / ‖s‖ ≤ (x ^ sigma + 1) / ‖s‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg s)
    _ ≤ (x ^ sigma + 1) / T := by
      exact div_le_div_of_nonneg_left (by positivity) hT hTnorm

theorem norm_dirichletExplicitFormulaKernel_horizontal_le_four_mul
    {x sigma t T : ℝ} (hx : 2 ≤ x)
    (hsigma : sigma ≤ 1 + 1 / Real.log x)
    (hT : 0 < T) (ht : T ≤ |t|) :
    ‖dirichletExplicitFormulaKernel x
        ((sigma : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * x / T := by
  have hxpos : 0 < x := by linarith
  have hxone : 1 ≤ x := by linarith
  have hxne : x ≠ 1 := by linarith
  have hpow : x ^ sigma ≤ x ^ (1 + 1 / Real.log x) :=
    Real.rpow_le_rpow_of_exponent_le hxone hsigma
  have hnum : x ^ sigma + 1 ≤ 4 * x := by
    calc
      x ^ sigma + 1 ≤ x ^ (1 + 1 / Real.log x) + 1 :=
        add_le_add hpow le_rfl
      _ = x * Real.exp 1 + 1 := by
        rw [Real.rpow_add hxpos, Real.rpow_one, one_div,
          Real.rpow_inv_log hxpos hxne]
      _ ≤ x * 3 + x :=
        add_le_add
          (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hxpos.le) hxone
      _ = 4 * x := by ring
  refine (norm_dirichletExplicitFormulaKernel_horizontal_le hxpos hT ht).trans ?_
  exact div_le_div_of_nonneg_right hnum hT.le

theorem norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x a b t T K : ℝ} (hx : 2 ≤ x) (hab : a ≤ b)
    (hb : b ≤ 1 + 1 / Real.log x) (hT : 0 < T) (ht : T ≤ |t|)
    (hK : 0 ≤ K)
    (hIntegrable : IntervalIntegrable
      (fun r : ℝ => dirichletExplicitFormulaIntegrand chi x
        ((r : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume a b)
    (hLogDeriv : ∀ r ∈ Set.Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction chi)
        ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K) :
    ‖∫ r in a..b,
        dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (4 * K * x / T) * (b - a) := by
  have hpoint : ∀ r ∈ Set.Icc a b,
      ‖dirichletExplicitFormulaIntegrand chi x
        ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 4 * K * x / T := by
    intro r hr
    have hrUpper : r ≤ 1 + 1 / Real.log x := hr.2.trans hb
    have hkernel :=
      norm_dirichletExplicitFormulaKernel_horizontal_le_four_mul
        hx hrUpper hT ht
    have hlog := hLogDeriv r hr
    rw [dirichletExplicitFormulaIntegrand, norm_mul, norm_neg]
    calc
      ‖logDeriv (DirichletCharacter.LFunction chi)
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletExplicitFormulaKernel x
            ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K * (4 * x / T) :=
        mul_le_mul hlog hkernel (norm_nonneg _) hK
      _ = 4 * K * x / T := by ring
  calc
    ‖∫ r in a..b,
        dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ r in a..b,
          ‖dirichletExplicitFormulaIntegrand chi x
            ((r : ℂ) + (t : ℂ) * Complex.I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _r in a..b, 4 * K * x / T :=
      intervalIntegral.integral_mono_on hab hIntegrable.norm
        intervalIntegrable_const hpoint
    _ = (4 * K * x / T) * (b - a) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
      ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

noncomputable def dirichletNontrivialLFunctionZeroShellFinset
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (T U : ℝ) : Finset ℂ :=
  dirichletNontrivialLFunctionZerosFinset chi U \
    dirichletNontrivialLFunctionZerosFinset chi T

theorem dirichletNontrivialZeroKernelSum_sub_eq_sum_zeroShell
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x : ℝ) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U) :
    dirichletNontrivialZeroKernelSum chi x U -
        dirichletNontrivialZeroKernelSum chi x T =
      ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℂ) *
            dirichletExplicitFormulaKernel x rho := by
  have hsubset :
      dirichletNontrivialLFunctionZerosFinset chi T ⊆
        dirichletNontrivialLFunctionZerosFinset chi U := by
    intro rho hrho
    rw [mem_dirichletNontrivialLFunctionZerosFinset_iff] at hrho ⊢
    refine ⟨hrho.1, ?_⟩
    rw [abs_of_nonneg (hT.trans hTU)]
    have hrhoT : |rho.im| ≤ T := by
      simpa [abs_of_nonneg hT] using hrho.2
    exact hrhoT.trans hTU
  rw [dirichletNontrivialZeroKernelSum,
    dirichletNontrivialZeroKernelSum,
    dirichletNontrivialLFunctionZeroShellFinset]
  exact (Finset.sum_sdiff_eq_sub hsubset).symm

theorem norm_dirichletExplicitFormulaKernel_le_two_mul_x_div_of_mem_zeroShell
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {x T U : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T) {rho : ℂ}
    (hrho : rho ∈
      dirichletNontrivialLFunctionZeroShellFinset chi T U) :
    ‖dirichletExplicitFormulaKernel x rho‖ ≤ 2 * x / T := by
  have hrhoU := (Finset.mem_sdiff.mp hrho).1
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrhoU).1
  have hheight : T ≤ |rho.im| := by
    have hrhoT := (Finset.mem_sdiff.mp hrho).2
    by_contra hnot
    apply hrhoT
    rw [mem_dirichletNontrivialLFunctionZerosFinset_iff,
      abs_of_nonneg (show 0 ≤ T by linarith)]
    exact ⟨hzero, le_of_not_ge hnot⟩
  have hkernel :
      ‖dirichletExplicitFormulaKernel x rho‖ ≤
        (x ^ rho.re + 1) / T := by
    simpa only [Complex.re_add_im] using
      (norm_dirichletExplicitFormulaKernel_horizontal_le
        (x := x) (sigma := rho.re) (t := rho.im) (T := T)
        (by linarith) (by linarith) hheight)
  have hpow : x ^ rho.re ≤ x := by
    calc
      x ^ rho.re ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hzero.2.2.le
      _ = x := Real.rpow_one x
  have hnum : x ^ rho.re + 1 ≤ 2 * x := by
    linarith [show (1 : ℝ) ≤ x by linarith]
  exact hkernel.trans
    (div_le_div_of_nonneg_right hnum (show 0 ≤ T by linarith))

theorem
    norm_dirichletNontrivialZeroKernelSum_sub_le_zeroShellMultiplicity
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x T U : ℝ} (hx : 2 ≤ x) (hT : 2 ≤ T)
    (hU : U ∈ Set.Icc T (T + 1)) :
    ‖dirichletNontrivialZeroKernelSum chi x U -
        dirichletNontrivialZeroKernelSum chi x T‖ ≤
      (2 * x / T) *
        ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℝ) := by
  rw [dirichletNontrivialZeroKernelSum_sub_eq_sum_zeroShell
    chi x (show 0 ≤ T by linarith) hU.1]
  calc
    _ ≤ ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ) *
            (2 * x / T) := by
      refine norm_sum_le_of_le _ fun rho hrho => ?_
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left
        (norm_dirichletExplicitFormulaKernel_le_two_mul_x_div_of_mem_zeroShell
          hx hT hrho) (Nat.cast_nonneg _)
    _ = (2 * x / T) *
        ∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℝ) := by
      rw [← Finset.sum_mul]
      ring

noncomputable def dirichletNontrivialLFunctionZeroWindowFinset
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (t : ℝ) : Finset ℂ :=
  (dirichletNontrivialLFunctionZerosFinset chi (|t| + 1)).filter
    fun rho => |rho.im - t| ≤ 1

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero

@[simp] theorem mem_dirichletNontrivialLFunctionZeroShellFinset_iff
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U) {rho : ℂ} :
    rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U ↔
      (DirichletCharacter.LFunction chi rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) ∧
        T < |rho.im| ∧ |rho.im| ≤ U := by
  rw [dirichletNontrivialLFunctionZeroShellFinset, Finset.mem_sdiff,
    mem_dirichletNontrivialLFunctionZerosFinset_iff,
    mem_dirichletNontrivialLFunctionZerosFinset_iff,
    abs_of_nonneg hT, abs_of_nonneg (hT.trans hTU)]
  constructor
  · rintro ⟨⟨hzero, hupper⟩, hnotLower⟩
    refine ⟨hzero, ?_, hupper⟩
    by_contra hlower
    exact hnotLower ⟨hzero, le_of_not_gt hlower⟩
  · rintro ⟨hzero, hlower, hupper⟩
    refine ⟨⟨hzero, hupper⟩, ?_⟩
    rintro ⟨_, hlower'⟩
    exact (not_lt_of_ge hlower') hlower

theorem IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {rho : ℂ} (hrho : DirichletCharacter.LFunction chi rho = 0 ∧
      0 < rho.re ∧ rho.re < 1)
    {t : ℝ} (hheight : |rho.im - t| ≤ 1) :
    dist rho ((2 : ℂ) + t * Complex.I) ≤ 6 :=
  (Metric.mem_closedBall.mp
    (mem_closedBall_three_of_openStrip_of_localHeight
      hrho.2.1 hrho.2.2 hheight)).trans (by norm_num)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem sum_natCast_le_finsum_intCast_pair
    {α : Type*} (S : Finset α) (m : α → ℕ)
    (D₁ D₂ : α → ℤ)
    (hD₁finite : D₁.support.Finite) (hD₂finite : D₂.support.Finite)
    (hD₁nonneg : 0 ≤ D₁) (hD₂nonneg : 0 ≤ D₂)
    (hm : ∀ a ∈ S, (m a : ℤ) ≤ D₁ a + D₂ a) :
    (∑ a ∈ S, (m a : ℝ)) ≤
      ((∑ᶠ a, D₁ a : ℤ) : ℝ) + ((∑ᶠ a, D₂ a : ℤ) : ℝ) := by
  have hs₁ : Summable D₁ := summable_of_hasFiniteSupport hD₁finite
  have hs₂ : Summable D₂ := summable_of_hasFiniteSupport hD₂finite
  have hb := (hs₁.add hs₂).sum_le_tsum S
    (fun a _ => add_nonneg (hD₁nonneg a) (hD₂nonneg a))
  rw [hs₁.tsum_add hs₂, tsum_eq_finsum hD₁finite, tsum_eq_finsum hD₂finite] at hb
  exact_mod_cast (Finset.sum_le_sum hm).trans hb

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_primitive_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
            (∑ rho ∈
                dirichletNontrivialLFunctionZeroShellFinset chi T U,
              (analyticOrderNatAt
                (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
              4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi T U hT hU
  let Dplus : ℂ → ℤ :=
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
      (closedBall ((2 : ℂ) + T * I) 6)
  let Dminus : ℂ → ℤ :=
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hDplusFinite : Dplus.support.Finite := by
    simpa [Dplus] using divisor_LFunction_closedBall_support_finite
      hchiNe ((2 : ℂ) + T * I) 6
  have hDminusFinite : Dminus.support.Finite := by
    simpa [Dminus] using divisor_LFunction_closedBall_support_finite
      hchiNe ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6
  have hDplusNonneg : 0 ≤ Dplus := by
    intro rho
    exact (divisor_LFunction_nonneg hchiNe
      (closedBall ((2 : ℂ) + T * I) 6)) rho
  have hDminusNonneg : 0 ≤ Dminus := by
    intro rho
    exact (divisor_LFunction_nonneg hchiNe
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)) rho
  have hcoeff : ∀ rho ∈
      dirichletNontrivialLFunctionZeroShellFinset chi T U,
      (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℤ) ≤
        Dplus rho + Dminus rho := by
    intro rho hrho
    obtain ⟨hzero, hlower, hupper⟩ :=
      (mem_dirichletNontrivialLFunctionZeroShellFinset_iff
        (show 0 ≤ T by linarith) hU.1).mp hrho
    by_cases him : 0 ≤ rho.im
    · rw [abs_of_nonneg him] at hlower hupper
      have hheight : |rho.im - T| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDplus : Dplus rho =
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) := by
        have happly := divisor_LFunction_radiusSix_apply hq chi hchi T rho
        rw [if_pos hdisk] at happly
        simpa [Dplus] using happly
      rw [hDplus]
      exact le_add_of_nonneg_right (hDminusNonneg rho)
    · have himNonpos : rho.im ≤ 0 := le_of_not_ge him
      rw [abs_of_nonpos himNonpos] at hlower hupper
      have hheight : |rho.im - (-T)| ≤ 1 := by
        rw [sub_neg_eq_add, abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDminus : Dminus rho =
          (analyticOrderNatAt
            (DirichletCharacter.LFunction chi) rho : ℤ) := by
        have happly := divisor_LFunction_radiusSix_apply hq chi hchi (-T) rho
        rw [if_pos hdisk] at happly
        simpa [Dminus] using happly
      rw [hDminus]
      exact le_add_of_nonneg_left (hDplusNonneg rho)
  have hsubmass := sum_natCast_le_finsum_intCast_pair
    (dirichletNontrivialLFunctionZeroShellFinset chi T U)
    (fun rho => analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho)
    Dplus Dminus hDplusFinite hDminusFinite
    hDplusNonneg hDminusNonneg hcoeff
  have hplus : ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    simpa [Dplus, abs_of_nonneg (show 0 ≤ T by linarith)] using
      hmass q hq chi hchi T
  have hminus : ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
    simpa [Dminus, abs_of_nonneg (show 0 ≤ T by linarith)] using
      hmass q hq chi hchi (-T)
  calc
    (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
        (analyticOrderNatAt
          (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
        ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) +
          ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) := hsubmass
    _ ≤ 2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) +
        2 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) :=
      add_le_add hplus hminus
    _ = 4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by ring

theorem radiusTwelveRiemannZetaSphere_geometry
    (t : ℝ) (z : ℂ)
    (hz : z ∈ sphere ((2 : ℂ) + t * I) 12) :
    -(10 : ℝ) ≤ z.re ∧ z.re ≤ 14 ∧
      |z.im| + 2 ≤ 7 * (|t| + 2) ∧
        ‖z‖ ≤ 7 * (|t| + 2) := by
  obtain ⟨hlo, hhi, him⟩ :=
    radiusTwelveSphere_geometry t z hz
  refine ⟨hlo, hhi, him, ?_⟩
  have hn := norm_le_of_mem_closedBall (sphere_subset_closedBall hz)
  have hc : ‖(2 : ℂ) + t * I‖ ≤ 2 + |t| := by
    simpa [Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
  linarith only [hn, hc, abs_nonneg t]

theorem exists_pos_norm_riemannZeta₁_closedBall_one_le_radiusTwelve :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖riemannZeta₁ z‖ ≤ C :=
  exists_pos_norm_riemannZeta₁_closedBall_one_le

theorem exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 12 →
          ‖riemannZeta₁ z‖ ≤ (|t| + 2) ^ E := by
  obtain ⟨Ccompact, _hCcompact, hcompact⟩ :=
    exists_pos_norm_riemannZeta₁_closedBall_one_le_radiusTwelve
  obtain ⟨Cgamma, hCgamma, hgamma⟩ :=
    exists_norm_gammaFactor_ratio_fixedStrip_le
  let K : ℝ := max Ccompact (8 * Cgamma * 7 ^ 11)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge K
  refine ⟨n + 21, by omega, ?_⟩
  intro t z hz
  obtain ⟨hzlo, _hzhi, hzheight, hznorm⟩ :=
    radiusTwelveRiemannZetaSphere_geometry t z hz
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := one_le_two.trans hT2
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  have hzsub : ‖z - 1‖ ≤ 8 * T := by
    calc
      ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 7 * T + 1 := add_le_add (by simpa [T] using hznorm) (by norm_num)
      _ ≤ 8 * T := by linarith
  have hKpow : K ≤ T ^ n := by
    calc
      K ≤ (n : ℝ) := hn
      _ ≤ 2 ^ n := natCast_le_two_pow n
      _ ≤ T ^ n := pow_le_pow_left₀ (by norm_num) hT2 n
  have h120 : (120 : ℝ) ≤ T ^ 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2 7
    norm_num at h ⊢
    linarith
  by_cases hright : (1 / 2 : ℝ) ≤ z.re
  · have habel := norm_riemannZeta₁_le_abel z (by linarith)
    have hrightBound : ‖riemannZeta₁ z‖ ≤ T ^ 9 := by
      calc
        ‖riemannZeta₁ z‖ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ / z.re := habel
        _ ≤ 7 * T + (7 * T) * (8 * T) / (1 / 2 : ℝ) := by gcongr
        _ = 7 * T + 112 * T ^ 2 := by ring
        _ ≤ 120 * T ^ 2 := by nlinarith [sq_nonneg T]
        _ ≤ T ^ 7 * T ^ 2 :=
          mul_le_mul_of_nonneg_right h120 (sq_nonneg T)
        _ = T ^ 9 := by ring
    exact hrightBound.trans (pow_le_pow_right₀ hT1 (by omega))
  · have hzleft : z.re ≤ (1 / 2 : ℝ) := le_of_not_ge hright
    by_cases hzsmall : ‖z‖ ≤ 1
    · have hzball : z ∈ closedBall (0 : ℂ) 1 := by
        simpa [mem_closedBall, dist_zero_right] using hzsmall
      calc
        ‖riemannZeta₁ z‖ ≤ Ccompact := hcompact z hzball
        _ ≤ K := le_max_left _ _
        _ ≤ T ^ n := hKpow
        _ ≤ T ^ (n + 21) := pow_le_pow_right₀ hT1 (by omega)
    · have hz0 : z ≠ 0 := by
        intro h
        subst z
        simp at hzsmall
      have hreflect := riemannZeta₁_eq_reflection_of_re_le z hz0 hzleft
      have hreflectNorm : ‖1 - z‖ ≤ 8 * T := by
        rw [show 1 - z = -(z - 1) by ring, norm_neg]
        exact hzsub
      have hreflectSub : ‖(1 - z) - 1‖ ≤ 7 * T := by
        simpa only [sub_sub_cancel_left, norm_neg] using
          (show ‖z‖ ≤ 7 * T by simpa [T] using hznorm)
      have hreflectAbel :=
        norm_riemannZeta₁_le_abel (1 - z) (by simp; linarith)
      have hreflectBound : ‖riemannZeta₁ (1 - z)‖ ≤ T ^ 9 := by
        calc
          ‖riemannZeta₁ (1 - z)‖ ≤
              ‖1 - z‖ + ‖1 - z‖ * ‖(1 - z) - 1‖ / (1 - z).re :=
            hreflectAbel
          _ ≤ 8 * T + (8 * T) * (7 * T) / (1 / 2 : ℝ) := by
            gcongr
            · simp
              linarith
          _ = 8 * T + 112 * T ^ 2 := by ring
          _ ≤ 120 * T ^ 2 := by nlinarith [sq_nonneg T]
          _ ≤ T ^ 7 * T ^ 2 :=
            mul_le_mul_of_nonneg_right h120 (sq_nonneg T)
          _ = T ^ 9 := by ring
      have hratio : ‖(1 - z) / z‖ ≤ 8 * T := by
        rw [norm_div]
        have hzOne : (1 : ℝ) ≤ ‖z‖ := le_of_not_ge hzsmall
        exact (div_le_iff₀ (norm_pos_iff.mpr hz0)).2 (by
          calc
            ‖1 - z‖ ≤ 8 * T := hreflectNorm
            _ ≤ 8 * T * ‖z‖ :=
              le_mul_of_one_le_right (by positivity) hzOne)
      have hgamma' := hgamma 1 (1 : DirichletCharacter ℂ 1) z hzlo hzleft
      have hgammaBound :
          ‖DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1)⁻¹ (1 - z) /
              DirichletCharacter.gammaFactor
                (1 : DirichletCharacter ℂ 1) z‖ ≤
            Cgamma * (7 * T) ^ 11 := by
        exact hgamma'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (by simpa [T] using hzheight) 11) hCgamma.le)
      have hinvOne : (1 : DirichletCharacter ℂ 1)⁻¹ = 1 := inv_one
      rw [hinvOne] at hgammaBound
      rw [hreflect, norm_mul, norm_mul]
      calc
        ‖(1 - z) / z‖ * ‖riemannZeta₁ (1 - z)‖ *
              ‖DirichletCharacter.gammaFactor
                    (1 : DirichletCharacter ℂ 1) (1 - z) /
                DirichletCharacter.gammaFactor
                    (1 : DirichletCharacter ℂ 1) z‖ ≤
            (8 * T) * T ^ 9 * (Cgamma * (7 * T) ^ 11) := by gcongr
        _ = (8 * Cgamma * 7 ^ 11) * T ^ 21 := by ring
        _ ≤ K * T ^ 21 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hT0 21)
        _ ≤ T ^ n * T ^ 21 :=
          mul_le_mul_of_nonneg_right hKpow (pow_nonneg hT0 21)
        _ = T ^ (n + 21) := by rw [pow_add]

theorem exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (t : ℝ) (z : ℂ),
        z ∈ sphere ((2 : ℂ) + t * I) 12 →
          ‖riemannZeta₁ z‖ ≤
            Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
              ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := by
  obtain ⟨E, _hE, habsolute⟩ :=
    exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le
  let A := max 37 (E + 2)
  refine ⟨A, Nat.le_max_left 37 (E + 2), ?_⟩
  intro t z hz
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hc1 : c ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [c] at this
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hc1]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    simpa using Complex.abs_re_le_norm ((1 : ℂ) + t * I)
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hc1)) |>.2 hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hcenterNe : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hc1) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hcenterNe, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hTcenter : (1 : ℝ) ≤ T ^ 2 * ‖riemannZeta₁ c‖ := by
    exact honeCenter.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg T]) (norm_nonneg _))
  have habs : ‖riemannZeta₁ z‖ ≤ T ^ E := by
    simpa [T, c] using habsolute t z (by simpa [c] using hz)
  have hEA : E + 2 ≤ A := Nat.le_max_right 37 (E + 2)
  have hpowEA : T ^ (E + 2) ≤ T ^ A :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T) hEA
  have hexp : Real.exp ((A : ℝ) * Real.log T) = T ^ A := by
    rw [Real.exp_nat_mul, Real.exp_log hTpos]
  calc
    ‖riemannZeta₁ z‖ ≤ T ^ E := habs
    _ = T ^ E * 1 := by ring
    _ ≤ T ^ E * (T ^ 2 * ‖riemannZeta₁ c‖) :=
      mul_le_mul_of_nonneg_left hTcenter (pow_nonneg hTpos.le E)
    _ = T ^ (E + 2) * ‖riemannZeta₁ c‖ := by rw [pow_add]; ring
    _ ≤ T ^ A * ‖riemannZeta₁ c‖ :=
      mul_le_mul_of_nonneg_right hpowEA (norm_nonneg _)
    _ = Real.exp ((A : ℝ) * Real.log T) * ‖riemannZeta₁ c‖ := by rw [hexp]
    _ = Real.exp ((A : ℝ) * Real.log (|t| + 2)) *
        ‖riemannZeta₁ ((2 : ℂ) + t * I)‖ := rfl

theorem analyticOnNhd_riemannZeta₁_fixedDisk :
    AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
  fun z _ => differentiable_riemannZeta₁.analyticAt z

theorem analyticOrderAt_riemannZeta₁_ne_top_fixedDisk (s : ℂ) :
    analyticOrderAt riemannZeta₁ s ≠ ⊤ :=
  analyticOrderAt_riemannZeta₁_ne_top s

theorem divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
    {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    MeromorphicOn.divisor riemannZeta₁ U s =
      (analyticOrderNatAt riemannZeta₁ s : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply
    (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U)) hsU]
  have hfinite := analyticOrderAt_riemannZeta₁_ne_top_fixedDisk s
  rw [← Nat.cast_analyticOrderNatAt hfinite, ENat.map_coe,
    WithTop.untop₀_coe]

theorem mem_support_divisor_riemannZeta₁_iff
    {U : Set ℂ} {s : ℂ} (hsU : s ∈ U) :
    s ∈ (MeromorphicOn.divisor riemannZeta₁ U).support ↔
      riemannZeta₁ s = 0 := by
  rw [Function.mem_support,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U)) hsU]
  have htop := analyticOrderAt_riemannZeta₁_ne_top_fixedDisk s
  lift analyticOrderAt riemannZeta₁ s to ℕ using htop with n hn
  simp only [ENat.map_coe, WithTop.untop₀_coe]
  constructor
  · intro hnInt
    have hnNat : n ≠ 0 := by exact_mod_cast hnInt
    have horder : analyticOrderAt riemannZeta₁ s ≠ 0 := by
      rw [← hn]
      exact_mod_cast hnNat
    exact (differentiable_riemannZeta₁.analyticAt s
      |>.analyticOrderAt_ne_zero).mp horder
  · intro hzero
    have horder : analyticOrderAt riemannZeta₁ s ≠ 0 :=
      (differentiable_riemannZeta₁.analyticAt s
        |>.analyticOrderAt_ne_zero).mpr hzero
    rw [← hn] at horder
    exact_mod_cast horder

theorem divisor_riemannZeta₁_nonneg (U : Set ℂ) :
    0 ≤ MeromorphicOn.divisor riemannZeta₁ U :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (analyticOnNhd_riemannZeta₁_fixedDisk.mono (Set.subset_univ U))

theorem divisor_riemannZeta₁_closedBall_support_finite (c : ℂ) (R : ℝ) :
    (MeromorphicOn.divisor riemannZeta₁
      (closedBall c R)).support.Finite :=
  (analyticOnNhd_riemannZeta₁_fixedDisk.mono
      (Set.subset_univ (closedBall c R))).meromorphicOn
    |>.divisor_support_finite_of_subset (isCompact_closedBall c R)
      Set.Subset.rfl

theorem neg_logDeriv_riemannZeta_eq_pole_sub_regularized_of_ne_zero
    (s : ℂ) (hsOne : s ≠ 1) (hsZero : riemannZeta s ≠ 0) :
    -logDeriv riemannZeta s =
      (s - 1)⁻¹ - logDeriv riemannZeta₁ s := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hsOne
  have hzetaOne : riemannZeta₁ s ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hsOne
    rw [hzero, mul_zero] at hfactor
    exact hsZero hfactor
  rw [logDeriv_apply, logDeriv_apply,
    deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hsOne,
    riemannZeta_eq_inv_sub_mul hsOne]
  field_simp [hsub, hzetaOne]
  ring

theorem
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (t : ℝ) (s : ℂ),
        s ∈ closedBall ((2 : ℂ) + t * I) 3 →
          riemannZeta₁ s ≠ 0 →
            ‖logDeriv riemannZeta₁ s -
                ∑ᶠ rho : ℂ,
                  ((MeromorphicOn.divisor riemannZeta₁
                    (closedBall ((2 : ℂ) + t * I) 6)) rho : ℂ) /
                      (s - rho)‖ ≤
              16 * ((A : ℝ) * Real.log (|t| + 2)) / 3 := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t s hs hfs
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let M : ℝ := (A : ℝ) * Real.log T
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hM : 0 ≤ M :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith))
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (4 * (3 : ℝ))) :=
    analyticOnNhd_riemannZeta₁_fixedDisk.mono
      (Set.subset_univ (closedBall c (4 * (3 : ℝ))))
  have hcOne : c ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hc : riemannZeta₁ c ≠ 0 := by
    intro hzero
    have hfactor := riemannZeta_eq_inv_sub_mul hcOne
    rw [hzero, mul_zero] at hfactor
    exact hzeta hfactor
  have hbound : ∀ z ∈ sphere c (4 * (3 : ℝ)),
      ‖riemannZeta₁ z‖ ≤ Real.exp M * ‖riemannZeta₁ c‖ := by
    intro z hz
    norm_num at hz
    simpa [c, M, T] using hgrowth t z (by simpa [c] using hz)
  have hfixed := norm_logDeriv_sub_divisor_finsum_le
    (f := riemannZeta₁) (c := c) (s := s) (R := (3 : ℝ)) (M := M)
    (by norm_num) hM hf hc hbound (by simpa [c] using hs) hfs
  rw [show (2 : ℝ) * 3 = 6 by norm_num] at hfixed
  simpa [M, T, mul_assoc] using hfixed

theorem exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ t : ℝ,
        ((∑ᶠ rho : ℂ,
            MeromorphicOn.divisor riemannZeta₁
              (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
          2 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hgrowth⟩ :=
    exists_nat_norm_riemannZeta₁_radiusTwelveSphere_le_exp_mul_center
  refine ⟨A, hA, ?_⟩
  intro t
  let c : ℂ := (2 : ℂ) + t * I
  let T : ℝ := |t| + 2
  let K : ℝ := (A : ℝ) * Real.log T
  let M : ℝ := Real.exp K * ‖riemannZeta₁ c‖
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hcOne : c ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hzeta : riemannZeta c ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [c])
  have hcenter : riemannZeta₁ c = (c - 1) * riemannZeta c := by
    rw [riemannZeta_eq_inv_sub_mul hcOne]
    field_simp
  have hcsubNorm : (1 : ℝ) ≤ ‖c - 1‖ := by
    rw [show c - 1 = (1 : ℂ) + t * I by dsimp [c]; ring]
    simpa using Complex.abs_re_le_norm ((1 : ℂ) + t * I)
  have hcsubInv : ‖(c - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hcOne)) |>.2
      hcsubNorm
  have hzetaInv : ‖(riemannZeta c)⁻¹‖ ≤ 3 := by
    have h := norm_inv_LFunction_two_add_mul_I_le_three
      (1 : DirichletCharacter ℂ 1) t
    simpa [DirichletCharacter.LFunction_modOne_eq, c] using h
  have hcenterInv : ‖(riemannZeta₁ c)⁻¹‖ ≤ 3 := by
    rw [hcenter, mul_inv_rev, norm_mul]
    nlinarith [mul_le_mul hcsubInv hzetaInv (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1)]
  have hc : riemannZeta₁ c ≠ 0 := by
    rw [hcenter]
    exact mul_ne_zero (sub_ne_zero.mpr hcOne) hzeta
  have honeCenter : (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := by
    calc
      (1 : ℝ) = ‖(riemannZeta₁ c)⁻¹ * riemannZeta₁ c‖ := by
        rw [inv_mul_cancel₀ hc, norm_one]
      _ = ‖(riemannZeta₁ c)⁻¹‖ * ‖riemannZeta₁ c‖ := norm_mul _ _
      _ ≤ 3 * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hcenterInv (norm_nonneg _)
  have hKnonneg : 0 ≤ K :=
    mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg hT1)
  have hexp : Real.exp K = T ^ A := by
    dsimp [K]
    rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < T)]
  have hthreeExp : (3 : ℝ) ≤ Real.exp K := by
    rw [hexp]
    have h2A : (2 : ℝ) ^ 2 ≤ T ^ A := by
      calc
        (2 : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by norm_num) hT2 2
        _ ≤ T ^ A := pow_le_pow_right₀ hT1 (by omega)
    norm_num at h2A ⊢
    linarith
  have hM : 1 ≤ M := by
    calc
      (1 : ℝ) ≤ 3 * ‖riemannZeta₁ c‖ := honeCenter
      _ ≤ Real.exp K * ‖riemannZeta₁ c‖ :=
        mul_le_mul_of_nonneg_right hthreeExp (norm_nonneg _)
      _ = M := rfl
  have hf : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c |(12 : ℝ)|) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hbound : ∀ z ∈ sphere c |(12 : ℝ)|, ‖riemannZeta₁ z‖ ≤ M := by
    intro z hz
    simpa [M, K, T, c] using hgrowth t z (by simpa using hz)
  have hjensen := hf.sum_divisor_le
    (r := (6 : ℝ)) (R := (12 : ℝ)) (M := M)
    (by norm_num) (by norm_num) hM hc hbound
  rw [show |(6 : ℝ)| = 6 by norm_num] at hjensen
  norm_num at hjensen
  have hratio : M / ‖riemannZeta₁ c‖ = Real.exp K := by
    dsimp [M]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hc)
  have hquot : K / Real.log 2 ≤ 2 * K := by
    apply (div_le_iff₀ (by positivity : 0 < Real.log 2)).2
    nlinarith [Real.log_two_gt_d9]
  calc
    ((∑ᶠ rho : ℂ,
        MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 6) rho : ℤ) : ℝ) ≤
        Real.log (M / ‖riemannZeta₁ c‖) / Real.log 2 := by
          simpa [c] using hjensen
    _ = K / Real.log 2 := by rw [hratio, Real.log_exp]
    _ ≤ 2 * K := hquot
    _ = 2 * (A : ℝ) * Real.log (|t| + 2) := by
      simp [K, T]
      ring

theorem analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one
    {rho : ℂ} (hrho : rho ≠ 1) :
    analyticOrderNatAt
        (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1)) rho =
      analyticOrderNatAt riemannZeta₁ rho := by
  rw [DirichletCharacter.LFunction_modOne_eq]
  have heq : riemannZeta₁ =ᶠ[𝓝 rho]
      fun s => (s - 1) * riemannZeta s := by
    filter_upwards [eventually_ne_nhds hrho] with s hs
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp [sub_ne_zero.mpr hs]
  have hlinear : AnalyticAt ℂ (fun s : ℂ => s - 1) rho := by fun_prop
  have hzeta : AnalyticAt ℂ riemannZeta rho :=
    analyticOn_riemannZeta rho (by simpa using hrho)
  have horder :
      analyticOrderAt riemannZeta₁ rho =
        analyticOrderAt riemannZeta rho := by
    calc
      analyticOrderAt riemannZeta₁ rho =
          analyticOrderAt (fun s => (s - 1) * riemannZeta s) rho :=
        analyticOrderAt_congr heq
      _ = analyticOrderAt (fun s : ℂ => s - 1) rho +
          analyticOrderAt riemannZeta rho :=
        analyticOrderAt_mul hlinear hzeta
      _ = 0 + analyticOrderAt riemannZeta rho := by
        rw [hlinear.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hrho)]
      _ = analyticOrderAt riemannZeta rho := zero_add _
  exact congrArg ENat.toNat horder.symm

theorem
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_modOne_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
        (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset
            (1 : DirichletCharacter ℂ 1) T U,
          (analyticOrderNatAt
            (DirichletCharacter.LFunction
              (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
          4 * (A : ℝ) * Real.log (T + 2) := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  refine ⟨A, hA, ?_⟩
  intro T U hT hU
  let Dplus : ℂ → ℤ :=
    MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + T * I) 6)
  let Dminus : ℂ → ℤ :=
    MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)
  have hDplusFinite : Dplus.support.Finite := by
    simpa [Dplus] using divisor_riemannZeta₁_closedBall_support_finite
      ((2 : ℂ) + T * I) 6
  have hDminusFinite : Dminus.support.Finite := by
    simpa [Dminus] using divisor_riemannZeta₁_closedBall_support_finite
      ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6
  have hDplusNonneg : 0 ≤ Dplus := by
    intro rho
    exact (divisor_riemannZeta₁_nonneg
      (closedBall ((2 : ℂ) + T * I) 6)) rho
  have hDminusNonneg : 0 ≤ Dminus := by
    intro rho
    exact (divisor_riemannZeta₁_nonneg
      (closedBall ((2 : ℂ) + ((-T : ℝ) : ℂ) * I) 6)) rho
  have hcoeff : ∀ rho ∈ dirichletNontrivialLFunctionZeroShellFinset
      (1 : DirichletCharacter ℂ 1) T U,
      (analyticOrderNatAt
          (DirichletCharacter.LFunction
            (1 : DirichletCharacter ℂ 1)) rho : ℤ) ≤
        Dplus rho + Dminus rho := by
    intro rho hrho
    obtain ⟨hzero, hlower, hupper⟩ :=
      (mem_dirichletNontrivialLFunctionZeroShellFinset_iff
        (show 0 ≤ T by linarith) hU.1).mp hrho
    have hrhoOne : rho ≠ 1 := by
      intro hrho
      have hre := congrArg Complex.re hrho
      norm_num at hre
      linarith [hzero.2.2]
    have horder :=
      analyticOrderNatAt_LFunction_modOne_eq_riemannZeta₁_of_ne_one hrhoOne
    by_cases him : 0 ≤ rho.im
    · rw [abs_of_nonneg him] at hlower hupper
      have hheight : |rho.im - T| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDplus : Dplus rho =
          (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
        dsimp [Dplus]
        exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
          (mem_closedBall.mpr hdisk)
      rw [horder, hDplus]
      exact le_add_of_nonneg_right (hDminusNonneg rho)
    · have himNonpos : rho.im ≤ 0 := le_of_not_ge him
      rw [abs_of_nonpos himNonpos] at hlower hupper
      have hheight : |rho.im - (-T)| ≤ 1 := by
        rw [sub_neg_eq_add, abs_le]
        constructor <;> linarith [hU.2]
      have hdisk := IsDirichletNontrivialLFunctionZero.dist_two_add_mul_I_le_six
          hzero hheight
      have hDminus : Dminus rho =
          (analyticOrderNatAt riemannZeta₁ rho : ℤ) := by
        dsimp [Dminus]
        exact divisor_riemannZeta₁_apply_eq_analyticOrderNatAt
          (mem_closedBall.mpr hdisk)
      rw [horder, hDminus]
      exact le_add_of_nonneg_left (hDplusNonneg rho)
  have hsubmass := sum_natCast_le_finsum_intCast_pair
    (dirichletNontrivialLFunctionZeroShellFinset
      (1 : DirichletCharacter ℂ 1) T U)
    (fun rho => analyticOrderNatAt
      (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1)) rho)
    Dplus Dminus hDplusFinite hDminusFinite
    hDplusNonneg hDminusNonneg hcoeff
  have hplus : ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log (T + 2) := by
    simpa [Dplus, abs_of_nonneg (show 0 ≤ T by linarith)] using hmass T
  have hminus : ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * Real.log (T + 2) := by
    simpa [Dminus, abs_of_nonneg (show 0 ≤ T by linarith)] using hmass (-T)
  calc
    (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset
        (1 : DirichletCharacter ℂ 1) T U,
      (analyticOrderNatAt
        (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1)) rho : ℝ)) ≤
        ((∑ᶠ rho, Dplus rho : ℤ) : ℝ) +
          ((∑ᶠ rho, Dminus rho : ℤ) : ℝ) := hsubmass
    _ ≤ 2 * (A : ℝ) * Real.log (T + 2) +
        2 * (A : ℝ) * Real.log (T + 2) := add_le_add hplus hminus
    _ = 4 * (A : ℝ) * Real.log (T + 2) := by ring

theorem
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_of_isPrimitive_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (T U : ℝ), 2 ≤ T → U ∈ Set.Icc T (T + 1) →
            (∑ rho ∈
                dirichletNontrivialLFunctionZeroShellFinset chi T U,
              (analyticOrderNatAt
                (DirichletCharacter.LFunction chi) rho : ℝ)) ≤
              4 * (A : ℝ) * Real.log ((q : ℝ) * (T + 2)) := by
  obtain ⟨Ap, hAp, hprimitive⟩ :=
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_primitive_le
  obtain ⟨Az, hAz, hzeta⟩ :=
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_modOne_le
  let A := max Ap Az
  refine ⟨A, hAp.trans (Nat.le_max_left Ap Az), ?_⟩
  intro q _ chi hchi T U hT hU
  have hlogNonneg : 0 ≤ Real.log ((q : ℝ) * (T + 2)) := by
    apply Real.log_nonneg
    have hq : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    nlinarith [mul_le_mul hq
      (show (1 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
  by_cases hqOne : q = 1
  · subst q
    have hchiOne : chi = (1 : DirichletCharacter ℂ 1) :=
      Subsingleton.elim _ _
    subst chi
    have hz := hzeta T U hT hU
    have hAzA : (Az : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_right Ap Az
    simpa only [Nat.cast_one, one_mul] using
      hz.trans (by nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 2)])
  · have hq : 1 < q := by
      have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
      omega
    have hp := hprimitive q hq chi hchi T U hT hU
    have hApA : (Ap : ℝ) ≤ A := by
      exact_mod_cast Nat.le_max_left Ap Az
    exact hp.trans (by nlinarith)

theorem
    exists_nat_norm_dirichletNontrivialZeroKernelSum_selected_sub_requested_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
            U ∈ Set.Icc T (T + 1) →
              ‖dirichletNontrivialZeroKernelSum chi x U -
                  dirichletNontrivialZeroKernelSum chi x T‖ ≤
                32 * (A : ℝ) *
                  dirichletExplicitFormulaErrorScale x q T := by
  obtain ⟨A, hA, hmass⟩ :=
    exists_nat_sum_dirichletNontrivialZeroShellMultiplicity_of_isPrimitive_le
  refine ⟨A, hA, ?_⟩
  intro q _ chi hchi x T U hT hTx hU
  let L : ℝ := Real.log ((q : ℝ) * x)
  let M : ℝ := Real.log ((q : ℝ) * (T + 2))
  have hx : 2 ≤ x := hT.trans hTx
  have hxpos : 0 < x := by linarith
  have hTpos : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hqxPos : 0 < (q : ℝ) * x := mul_pos (by linarith) hxpos
  have hT2xSq : T + 2 ≤ x ^ 2 := by
    have hproduct : 0 ≤ (x - 2) * (x + 1) :=
      mul_nonneg (sub_nonneg.mpr hx) (by linarith)
    nlinarith
  have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hscale : (q : ℝ) * (T + 2) ≤ ((q : ℝ) * x) ^ 2 := by
    calc
      (q : ℝ) * (T + 2) ≤ (q : ℝ) * x ^ 2 :=
        mul_le_mul_of_nonneg_left hT2xSq hq0
      _ ≤ (q : ℝ) ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_right hqSq (sq_nonneg x)
      _ = ((q : ℝ) * x) ^ 2 := by ring_nf
  have hMle : M ≤ 2 * L := by
    dsimp [M, L]
    calc
      Real.log ((q : ℝ) * (T + 2)) ≤
          Real.log (((q : ℝ) * x) ^ 2) :=
        Real.log_le_log (mul_pos (by linarith) (by linarith)) hscale
      _ = 2 * Real.log ((q : ℝ) * x) := by
        rw [Real.log_pow]
        norm_num
  have hLhalf : (1 / 2 : ℝ) ≤ L := by
    have htwo : (2 : ℝ) ≤ (q : ℝ) * x := by
      nlinarith [mul_le_mul hq hx (by norm_num : (0 : ℝ) ≤ 2) hq0]
    have hhalfTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos
        (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    exact hhalfTwo.trans (by
      simpa [L] using Real.log_le_log (by norm_num) htwo)
  have hL0 : 0 ≤ L := by linarith
  have hMfour : M ≤ 4 * L ^ 2 := by
    have hLlinear : L ≤ 2 * L ^ 2 := by
      nlinarith [sq_nonneg (L - 1 / 2)]
    linarith
  have hkernel :=
    norm_dirichletNontrivialZeroKernelSum_sub_le_zeroShellMultiplicity
      chi hx hT hU
  have hshell := hmass q chi hchi T U hT hU
  have hfactor : 0 ≤ 2 * x / T := by positivity
  calc
    ‖dirichletNontrivialZeroKernelSum chi x U -
        dirichletNontrivialZeroKernelSum chi x T‖ ≤
        (2 * x / T) *
          (∑ rho ∈ dirichletNontrivialLFunctionZeroShellFinset chi T U,
            (analyticOrderNatAt
              (DirichletCharacter.LFunction chi) rho : ℝ)) := hkernel
    _ ≤ (2 * x / T) *
        (4 * (A : ℝ) * M) :=
      mul_le_mul_of_nonneg_left (by simpa [M] using hshell) hfactor
    _ = 8 * ((A : ℝ) * x / T) * M := by ring_nf
    _ ≤ 8 * ((A : ℝ) * x / T) * (4 * L ^ 2) := by
      exact mul_le_mul_of_nonneg_left hMfour (by positivity)
    _ = 32 * (A : ℝ) *
        dirichletExplicitFormulaErrorScale x q T := by
      rw [dirichletExplicitFormulaErrorScale]
      dsimp [L]
      ring_nf

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
open scoped Interval

theorem one_le_dirichletHorizontalLogScale
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T) :
    (1 : ℝ) ≤ Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hscale : (4 : ℝ) ≤ (q : ℝ) * (T + 2) := by
    nlinarith [mul_le_mul hq (show (4 : ℝ) ≤ T + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ q)]
  have hlogFour : (1 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    nlinarith [Real.log_two_gt_d9]
  exact hlogFour.le.trans (Real.log_le_log (by norm_num) hscale)

theorem exists_nat_norm_logDeriv_LFunction_primitive_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ t : ℝ,
            ‖logDeriv (DirichletCharacter.LFunction chi)
              (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
              10 * (A : ℝ) *
                Real.log ((q : ℝ) * (|t| + 2)) := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro q _ hq chi hchi t
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  let D : ℂ → ℤ :=
    MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
      (closedBall ((2 : ℂ) + t * I) 6)
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hscaleFour : (4 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by
    nlinarith [mul_le_mul hqTwo
      (show (2 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
      (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ q)]
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by linarith)
  have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hsSub : s - ((2 : ℂ) + t * I) = ((-5 / 2 : ℝ) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [hsSub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hsNonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
    intro hsZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        chi hchi t hsZero
    rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
      sub_self, norm_zero] at hsep
    norm_num at hsep
  have hAfAReal : (Af : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_left Af Ad
  have hAdAReal : (Ad : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_right Af Ad
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hresidual0 := hfixed q hq chi hchi t s hsDisk hsNonzero
  have hresidual :
      ‖logDeriv (DirichletCharacter.LFunction chi) s -
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
        16 * ((A : ℝ) * L) / 3 := by
    calc
      _ ≤ 16 * ((Af : ℝ) * L) / 3 := by
        simpa [D, L] using hresidual0
      _ ≤ 16 * ((A : ℝ) * L) / 3 := by
        gcongr
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hDfinite : D.support.Finite := by
    simpa [D] using divisor_LFunction_closedBall_support_finite hchiNe
      ((2 : ℂ) + t * I) 6
  have hDnonneg : 0 ≤ D := by
    intro rho
    exact (divisor_LFunction_nonneg hchiNe
      (closedBall ((2 : ℂ) + t * I) 6)) rho
  have hDsep : ∀ rho ∈ D.support, (1 / 2 : ℝ) ≤ ‖s - rho‖ := by
    intro rho hrho
    have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
      (MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
          (by simpa [D] using hrho)
    have hrhoZero : DirichletCharacter.LFunction chi rho = 0 :=
      (mem_support_divisor_LFunction_iff hchiNe hrhoDisk).1
        (by simpa [D] using hrho)
    simpa [s] using
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        chi hchi t hrhoZero
  have hsum0 := norm_finsum_intCast_div_sub_le D hDfinite hDnonneg
    (show (0 : ℝ) < 1 / 2 by norm_num) hDsep
  have hmass0 := hmass q hq chi hchi t
  have hmassA : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * L := by
    calc
      _ ≤ 2 * (Ad : ℝ) * L := by simpa [D, L] using hmass0
      _ ≤ 2 * (A : ℝ) * L := by gcongr
  have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      4 * (A : ℝ) * L := by
    calc
      _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / (1 / 2) := hsum0
      _ ≤ (2 * (A : ℝ) * L) / (1 / 2) := by gcongr
      _ = 4 * (A : ℝ) * L := by ring
  calc
    ‖logDeriv (DirichletCharacter.LFunction chi) s‖ =
        ‖(logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
    _ ≤ ‖logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
          ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
    _ ≤ 16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L :=
      add_le_add hresidual hsum
    _ ≤ 10 * (A : ℝ) * L := by
      nlinarith [mul_nonneg hA0 hL0]
    _ = 10 * (A : ℝ) *
        Real.log ((q : ℝ) * (|t| + 2)) := rfl

theorem intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_leftEdge
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (x U : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
      MeasureTheory.volume (-U) U := by
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hnonzero : ∀ t : ℝ, DirichletCharacter.LFunction chi
      (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
    intro t htZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        chi hchi t htZero
    rw [sub_self, norm_zero] at hsep
    norm_num at hsep
  have hpath : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcontinuous : Continuous (fun t : ℝ =>
      dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff := differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
      hchiNe x (hnonzero t)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I)
      hpath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand chi x ∘
        fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I) t
    exact hcomp
  exact hcontinuous.intervalIntegrable _ _

theorem exists_nat_norm_logDeriv_LFunction_modOne_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ t : ℝ,
        ‖logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ 1))
            (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
          10 * (A : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro t
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  let D : ℂ → ℤ := MeromorphicOn.divisor riemannZeta₁
    (closedBall ((2 : ℂ) + t * I) 6)
  let L : ℝ := Real.log (|t| + 2)
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by linarith [abs_nonneg t])
  have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
    rw [mem_closedBall, Complex.dist_eq]
    have hsSub : s - ((2 : ℂ) + t * I) = ((-5 / 2 : ℝ) : ℂ) := by
      dsimp [s]
      push_cast
      ring
    rw [hsSub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hsOne : s ≠ 1 := by
    intro hsEq
    have hre := congrArg Complex.re hsEq
    norm_num [s] at hre
  have hsZeta : riemannZeta s ≠ 0 := by
    intro hsZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t (by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hsZero)
    rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
      sub_self, norm_zero] at hsep
    norm_num at hsep
  have hsZetaOne : riemannZeta₁ s ≠ 0 := by
    intro hsZero
    have hfactor := riemannZeta_eq_inv_sub_mul hsOne
    rw [hsZero, mul_zero] at hfactor
    exact hsZeta hfactor
  have hAfAReal : (Af : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_left Af Ad
  have hAdAReal : (Ad : ℝ) ≤ A := by
    exact_mod_cast Nat.le_max_right Af Ad
  have hA37 : 37 ≤ A := hAf.trans (Nat.le_max_left Af Ad)
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hresidual0 := hfixed t s hsDisk hsZetaOne
  have hresidual :
      ‖logDeriv riemannZeta₁ s -
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
        16 * ((A : ℝ) * L) / 3 := by
    calc
      _ ≤ 16 * ((Af : ℝ) * L) / 3 := by
        simpa [D, L] using hresidual0
      _ ≤ 16 * ((A : ℝ) * L) / 3 := by gcongr
  have hDfinite : D.support.Finite := by
    simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
      ((2 : ℂ) + t * I) 6
  have hDnonneg : 0 ≤ D := by
    intro rho
    exact (divisor_riemannZeta₁_nonneg
      (closedBall ((2 : ℂ) + t * I) 6)) rho
  have hDsep : ∀ rho ∈ D.support, (1 / 2 : ℝ) ≤ ‖s - rho‖ := by
    intro rho hrho
    have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
      (MeromorphicOn.divisor riemannZeta₁
        (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
          (by simpa [D] using hrho)
    have hrhoReg : riemannZeta₁ rho = 0 :=
      (mem_support_divisor_riemannZeta₁_iff hrhoDisk).1
        (by simpa [D] using hrho)
    have hrhoOne : rho ≠ 1 := by
      intro hrhoEq
      subst rho
      rw [riemannZeta₁_one] at hrhoReg
      exact one_ne_zero hrhoReg
    have hrhoZeta : riemannZeta rho = 0 := by
      have hfactor := riemannZeta_eq_inv_sub_mul hrhoOne
      rw [hrhoReg, mul_zero] at hfactor
      exact hfactor
    simpa [s, DirichletCharacter.LFunction_modOne_eq] using
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t (by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hrhoZeta)
  have hsum0 := norm_finsum_intCast_div_sub_le D hDfinite hDnonneg
    (show (0 : ℝ) < 1 / 2 by norm_num) hDsep
  have hmass0 := hmass t
  have hmassA : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
      2 * (A : ℝ) * L := by
    calc
      _ ≤ 2 * (Ad : ℝ) * L := by simpa [D, L] using hmass0
      _ ≤ 2 * (A : ℝ) * L := by gcongr
  have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
      4 * (A : ℝ) * L := by
    calc
      _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / (1 / 2) := hsum0
      _ ≤ (2 * (A : ℝ) * L) / (1 / 2) := by gcongr
      _ = 4 * (A : ℝ) * L := by ring
  have hregular : ‖logDeriv riemannZeta₁ s‖ ≤
      16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L := by
    calc
      ‖logDeriv riemannZeta₁ s‖ =
          ‖(logDeriv riemannZeta₁ s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
      _ ≤ ‖logDeriv riemannZeta₁ s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
            ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hresidual hsum
  have hsPoleNorm : (3 / 2 : ℝ) ≤ ‖s - 1‖ := by
    calc
      (3 / 2 : ℝ) = |(s - 1).re| := by norm_num [s]
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
  have hpole : ‖(s - 1)⁻¹‖ ≤ 2 / 3 := by
    rw [norm_inv]
    calc
      ‖s - 1‖⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
        by simpa [one_div] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2)
            hsPoleNorm
      _ = 2 / 3 := by norm_num
  have hrelation :=
    neg_logDeriv_riemannZeta_eq_pole_sub_regularized_of_ne_zero
      s hsOne hsZeta
  have hlogTwo : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hLhalf : (1 / 2 : ℝ) ≤ L := by
    nlinarith [Real.log_two_gt_d9]
  have hAreal : (37 : ℝ) ≤ A := by exact_mod_cast hA37
  have hALone : (1 : ℝ) ≤ (A : ℝ) * L := by nlinarith
  have hzetaBound : ‖logDeriv riemannZeta s‖ ≤
      10 * (A : ℝ) * L := by
    have heq : logDeriv riemannZeta s =
        logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
      linear_combination -hrelation
    rw [heq]
    calc
      ‖logDeriv riemannZeta₁ s - (s - 1)⁻¹‖ ≤
          ‖logDeriv riemannZeta₁ s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ (16 * ((A : ℝ) * L) / 3 + 4 * (A : ℝ) * L) +
          2 / 3 := add_le_add hregular hpole
      _ ≤ 10 * (A : ℝ) * L := by nlinarith
  simpa [s, L, DirichletCharacter.LFunction_modOne_eq] using hzetaBound

theorem intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_leftEdge
    (x U : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x
          (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
      MeasureTheory.volume (-U) U := by
  have hone : ∀ t : ℝ, (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 1 := by
    intro t ht
    have hre := congrArg Complex.re ht
    norm_num at hre
  have hnonzero : ∀ t : ℝ,
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
        (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
    intro t htZero
    have hsep :=
      one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
        (1 : DirichletCharacter ℂ 1)
        DirichletCharacter.isPrimitive_one_level_one t htZero
    rw [sub_self, norm_zero] at hsep
    norm_num at hsep
  have hpath : Continuous (fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcontinuous : Continuous (fun t : ℝ =>
      dirichletExplicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x
        (((-1 / 2 : ℝ) : ℂ) + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x (hone t) (hnonzero t)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I)
      hpath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x ∘
          fun r : ℝ => ((-1 / 2 : ℝ) : ℂ) + r * I) t
    exact hcomp
  exact hcontinuous.intervalIntegrable _ _

theorem log_selectedHeightScale_le_two_mul
    {q : ℕ} [NeZero q] {T U : ℝ} (hT : 2 ≤ T)
    (hU : U ∈ Icc T (T + 1)) :
    Real.log ((q : ℝ) * (|U| + 2)) ≤
      2 * Real.log ((q : ℝ) * (T + 2)) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hq
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hargPos : 0 < (q : ℝ) * (|U| + 2) := by positivity
  have hheight : U + 2 ≤ (T + 2) ^ 2 := by
    nlinarith [hU.2, sq_nonneg T]
  have hlevel : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
  have hscale : (q : ℝ) * (|U| + 2) ≤
      ((q : ℝ) * (T + 2)) ^ 2 := by
    rw [abs_of_nonneg hU0]
    calc
      (q : ℝ) * (U + 2) ≤ (q : ℝ) * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hheight hq0
      _ ≤ (q : ℝ) ^ 2 * (T + 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hlevel (sq_nonneg (T + 2))
      _ = ((q : ℝ) * (T + 2)) ^ 2 := by ring
  calc
    Real.log ((q : ℝ) * (|U| + 2)) ≤
        Real.log (((q : ℝ) * (T + 2)) ^ 2) :=
      Real.log_le_log hargPos hscale
    _ = 2 * Real.log ((q : ℝ) * (T + 2)) := by
      rw [Real.log_pow]
      norm_num

theorem exists_nat_norm_logDeriv_LFunction_primitive_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (q : ℕ) [NeZero q], 1 < q →
          ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
            ∀ (T U sigma : ℝ), 2 ≤ T →
              U ∈ Icc T (T + 1) →
                -1 ≤ sigma → sigma ≤ 3 →
                  (∀ rho : ℂ,
                    (rho ≠ 1 ∨ chi ≠ 1) →
                      DirichletCharacter.LFunction chi rho = 0 →
                        (1 / ((C : ℝ) *
                            Real.log ((q : ℝ) * (T + 2))) ≤
                          |U - rho.im|) ∧
                        (1 / ((C : ℝ) *
                            Real.log ((q : ℝ) * (T + 2))) ≤
                          |U + rho.im|)) →
                    ‖logDeriv (DirichletCharacter.LFunction chi)
                        ((sigma : ℂ) + U * I)‖ ≤
                      10 * (A : ℝ) * C *
                        Real.log ((q : ℝ) * (T + 2)) ^ 2 ∧
                    ‖logDeriv (DirichletCharacter.LFunction chi)
                        ((sigma : ℂ) - U * I)‖ ≤
                      10 * (A : ℝ) * C *
                        Real.log ((q : ℝ) * (T + 2)) ^ 2 := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_LFunction_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_LFunction_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro C hC q _ hq chi hchi T U sigma hT hU hsigmaLower
    hsigmaUpper hclear
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_dirichletHorizontalLogScale (q := q) hT
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hCLpos : 0 < (C : ℝ) * L :=
    mul_pos (by linarith) (by linarith)
  have hdelta : 0 < delta :=
    one_div_pos.mpr hCLpos
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hheightLog : Real.log ((q : ℝ) * (|U| + 2)) ≤ 2 * L := by
    simpa [L] using log_selectedHeightScale_le_two_mul (q := q) hT hU
  have hAfA : Af ≤ A := Nat.le_max_left Af Ad
  have hAdA : Ad ≤ A := Nat.le_max_right Af Ad
  have hAfAReal : (Af : ℝ) ≤ A := by exact_mod_cast hAfA
  have hAdAReal : (Ad : ℝ) ≤ A := by exact_mod_cast hAdA
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hbound : ∀ (t : ℝ), |t| = U →
      (∀ rho : ℂ, DirichletCharacter.LFunction chi rho = 0 →
        delta ≤ |t - rho.im|) →
      ∀ (r : ℝ), -1 ≤ r → r ≤ 3 →
        ‖logDeriv (DirichletCharacter.LFunction chi)
            ((r : ℂ) + t * I)‖ ≤
          10 * (A : ℝ) * C * L ^ 2 := by
    intro t htAbs hclearSigned r hrLower hrUpper
    let s : ℂ := (r : ℂ) + t * I
    let D : ℂ → ℤ :=
      MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
        (closedBall ((2 : ℂ) + t * I) 6)
    have hlogt : Real.log ((q : ℝ) * (|t| + 2)) ≤ 2 * L := by
      simpa [htAbs, abs_of_nonneg hU0] using hheightLog
    have hlogt0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
      apply Real.log_nonneg
      have hqOne : (1 : ℝ) ≤ q := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      nlinarith [mul_le_mul hqOne
        (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
        (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
    have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
      rw [mem_closedBall, Complex.dist_eq]
      have hsSub : s - ((2 : ℂ) + t * I) = ((r - 2 : ℝ) : ℂ) := by
        dsimp [s]
        push_cast
        ring
      rw [hsSub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hsNonzero : DirichletCharacter.LFunction chi s ≠ 0 := by
      intro hsZero
      have hsep := hclearSigned s hsZero
      have hsim : s.im = t := by simp [s]
      rw [hsim, sub_self, abs_zero] at hsep
      linarith
    have hresidual0 := hfixed q hq chi hchi t s hsDisk hsNonzero
    have hprodResidual :
        (Af : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) ≤
          (A : ℝ) * (2 * L) :=
      mul_le_mul hAfAReal hlogt hlogt0 hA0
    have hresidual :
        ‖logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
          32 * (A : ℝ) * L / 3 := by
      calc
        ‖logDeriv (DirichletCharacter.LFunction chi) s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
            16 * ((Af : ℝ) *
              Real.log ((q : ℝ) * (|t| + 2))) / 3 := by
          simpa [D] using hresidual0
        _ ≤ 16 * ((A : ℝ) * (2 * L)) / 3 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprodResidual (by norm_num)) (by norm_num)
        _ = 32 * (A : ℝ) * L / 3 := by ring
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_LFunction_closedBall_support_finite hchiNe
        ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_LFunction_nonneg hchiNe
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hDsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖ := by
      intro rho hrho
      have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 := by
        exact (MeromorphicOn.divisor (DirichletCharacter.LFunction chi)
          (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
            (by simpa [D] using hrho)
      have hrhoZero : DirichletCharacter.LFunction chi rho = 0 :=
        (mem_support_divisor_LFunction_iff hchiNe hrhoDisk).1 (by
          simpa [D] using hrho)
      calc
        delta ≤ |t - rho.im| := hclearSigned rho hrhoZero
        _ = |(s - rho).im| := by simp [s]
        _ ≤ ‖s - rho‖ := Complex.abs_im_le_norm _
    have hsum0 := norm_finsum_intCast_div_sub_le D hDfinite hDnonneg
      hdelta hDsep
    have hmass0 := hmass q hq chi hchi t
    have hprodMass :
        (Ad : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) ≤
          (A : ℝ) * (2 * L) :=
      mul_le_mul hAdAReal hlogt hlogt0 hA0
    have hmassBound :
        ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤ 4 * (A : ℝ) * L := by
      calc
        ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
            2 * (Ad : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := by
          simpa [D] using hmass0
        _ ≤ 2 * ((A : ℝ) * (2 * L)) := by nlinarith
        _ = 4 * (A : ℝ) * L := by ring
    have hsum :
        ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
          4 * (A : ℝ) * C * L ^ 2 := by
      calc
        ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
            ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := hsum0
        _ ≤ (4 * (A : ℝ) * L) / delta :=
          div_le_div_of_nonneg_right hmassBound hdelta.le
        _ = 4 * (A : ℝ) * C * L ^ 2 := by
          dsimp [delta]
          field_simp
    have hCLtwo : (2 : ℝ) ≤ (C : ℝ) * L := by
      nlinarith [mul_le_mul hCreal hLone (by norm_num : (0 : ℝ) ≤ 1) hC0]
    have hAL0 : 0 ≤ (A : ℝ) * L := mul_nonneg hA0 hL0
    have hscaleProduct :
        2 * ((A : ℝ) * L) ≤ ((C : ℝ) * L) * ((A : ℝ) * L) :=
      mul_le_mul_of_nonneg_right hCLtwo hAL0
    calc
      ‖logDeriv (DirichletCharacter.LFunction chi) s‖ =
          ‖(logDeriv (DirichletCharacter.LFunction chi) s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
      _ ≤ ‖logDeriv (DirichletCharacter.LFunction chi) s -
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
            ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := norm_add_le _ _
      _ ≤ 32 * (A : ℝ) * L / 3 +
            4 * (A : ℝ) * C * L ^ 2 := add_le_add hresidual hsum
      _ ≤ 10 * (A : ℝ) * C * L ^ 2 := by
        nlinarith [hscaleProduct]
  constructor
  · exact hbound U (abs_of_nonneg hU0)
      (fun rho hrho => (hclear rho (Or.inr hchiNe) hrho).1)
      sigma hsigmaLower hsigmaUpper
  · have hlower := hbound (-U) (by rw [abs_neg, abs_of_nonneg hU0])
        (fun rho hrho => by
          have hc := (hclear rho (Or.inr hchiNe) hrho).2
          convert hc using 1
          rw [show -U - rho.im = -(U + rho.im) by ring, abs_neg])
        sigma hsigmaLower hsigmaUpper
    simpa [L, sub_eq_add_neg] using hlower

theorem
    intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_horizontal
    {C q : ℕ} [NeZero q] (hC : 2 ≤ C) (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {T U : ℝ} (hT : 2 ≤ T) (_hU : U ∈ Icc T (T + 1))
    (hclear : ∀ rho : ℂ,
      (rho ≠ 1 ∨ chi ≠ 1) →
        DirichletCharacter.LFunction chi rho = 0 →
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
            |U - rho.im|) ∧
          (1 / ((C : ℝ) * Real.log ((q : ℝ) * (T + 2))) ≤
            |U + rho.im|))
    {x : ℝ} (_hx : 2 ≤ x) :
    IntervalIntegrable
        (fun sigma : ℝ =>
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) + U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) ∧
      IntervalIntegrable
        (fun sigma : ℝ =>
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) - U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) := by
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_dirichletHorizontalLogScale (q := q) hT
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hdelta : 0 < delta := by
    exact one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hupperNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction chi ((sigma : ℂ) + U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) + U * I) (Or.inr hchiNe) hsZero).1
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hlowerNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction chi ((sigma : ℂ) - U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) - U * I) (Or.inr hchiNe) hsZero).2
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hupperPath : Continuous (fun sigma : ℝ => (sigma : ℂ) + U * I) :=
    Complex.continuous_ofReal.add continuous_const
  have hlowerPath : Continuous (fun sigma : ℝ => (sigma : ℂ) - U * I) :=
    Complex.continuous_ofReal.sub continuous_const
  have hupperContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) + U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
        hchiNe x (hupperNonzero sigma)
    have hpathAt : ContinuousAt
        (fun r : ℝ => (r : ℂ) + U * I) sigma := hupperPath.continuousAt
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) + U * I) hpathAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand chi x ∘
        fun r : ℝ => (r : ℂ) + U * I) sigma
    exact hcomp
  have hlowerContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) - U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
        hchiNe x (hlowerNonzero sigma)
    have hpathAt : ContinuousAt
        (fun r : ℝ => (r : ℂ) - U * I) sigma := hlowerPath.continuousAt
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) - U * I) hpathAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand chi x ∘
        fun r : ℝ => (r : ℂ) - U * I) sigma
    exact hcomp
  exact ⟨hupperContinuous.intervalIntegrable _ _,
    hlowerContinuous.intervalIntegrable _ _⟩

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (q : ℕ) [NeZero q], 1 < q →
          ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
            ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
              U ∈ Icc T (T + 1) →
                (∀ rho : ℂ,
                  (rho ≠ 1 ∨ chi ≠ 1) →
                    DirichletCharacter.LFunction chi rho = 0 →
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U - rho.im|) ∧
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U + rho.im|)) →
                  ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                      dirichletExplicitFormulaIntegrand chi x
                        ((sigma : ℂ) + U * I)‖ ≤
                    640 * (A : ℝ) * C * x *
                      Real.log ((q : ℝ) * x) ^ 2 / T ∧
                  ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                      dirichletExplicitFormulaIntegrand chi x
                        ((sigma : ℂ) - U * I)‖ ≤
                    640 * (A : ℝ) * C * x *
                      Real.log ((q : ℝ) * x) ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_primitive_horizontal_le
  refine ⟨A, hA, ?_⟩
  intro C hC q _ hq chi hchi x T U hT hTx hU hclear
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + 1 / Real.log x
  let L : ℝ := Real.log ((q : ℝ) * (T + 2))
  let Q : ℝ := Real.log ((q : ℝ) * x)
  let K : ℝ := 10 * (A : ℝ) * C * L ^ 2
  have hx : 2 ≤ x := hT.trans hTx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [one_div_pos.mpr hlogx]
  have hlogHalf : (1 / 2 : ℝ) < Real.log x := by
    have hlogTwo : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    nlinarith [Real.log_two_gt_d9]
  have hinvLog : 1 / Real.log x ≤ 2 := by
    apply (div_le_iff₀ hlogx).2
    nlinarith
  have hbThree : b ≤ 3 := by
    dsimp [b]
    linarith
  have hlength : b - a ≤ 4 := by
    dsimp [a]
    linarith
  have hTpos : 0 < T := by linarith
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have htUpper : T ≤ |U| := by simpa [abs_of_nonneg hU0] using hU.1
  have htLower : T ≤ |-U| := by simpa [abs_neg] using htUpper
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_dirichletHorizontalLogScale (q := q) hT
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_horizontal
      hC hq chi hchi hT hU hclear hx
  have hupperLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction chi)
          ((r : ℂ) + U * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC q hq chi hchi T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L] using hp.1
  have hlowerLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction chi)
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC q hq chi hchi T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L, sub_eq_add_neg] using hp.2
  have hlowerIntegrable : IntervalIntegrable
      (fun r : ℝ => dirichletExplicitFormulaIntegrand chi x
        ((r : ℂ) + ((-U : ℝ) : ℂ) * I)) volume a b := by
    simpa [a, b, sub_eq_add_neg] using hintegrable.2
  have hupperRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      chi (x := x) (a := a) (b := b) (t := U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htUpper hK0
      (by simpa [a, b] using hintegrable.1) hupperLog
  have hlowerRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      chi (x := x) (a := a) (b := b) (t := -U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htLower hK0 hlowerIntegrable hlowerLog
  have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hsourceArg : (4 : ℝ) ≤ (q : ℝ) * x := by nlinarith
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact Real.log_nonneg (by linarith)
  have hbaseArgPos : 0 < (q : ℝ) * (T + 2) := by positivity
  have hargFirst : (q : ℝ) * (T + 2) ≤ 2 * ((q : ℝ) * x) := by
    have hheight : T + 2 ≤ 2 * x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hheight hq0]
  have hargSecond : 2 * ((q : ℝ) * x) ≤ ((q : ℝ) * x) ^ 2 := by
    nlinarith [hsourceArg, sq_nonneg ((q : ℝ) * x - 2)]
  have hLQ : L ≤ 2 * Q := by
    calc
      L = Real.log ((q : ℝ) * (T + 2)) := rfl
      _ ≤ Real.log (((q : ℝ) * x) ^ 2) :=
        Real.log_le_log hbaseArgPos (hargFirst.trans hargSecond)
      _ = 2 * Q := by
        rw [Real.log_pow]
        simp [Q]
  have hLsq : L ^ 2 ≤ 4 * Q ^ 2 := by
    calc
      L ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ hL0 hLQ 2
      _ = 4 * Q ^ 2 := by ring
  have hselectedUpper :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + U * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + U * I)‖ ≤ (4 * K * x / T) * (b - a) := hupperRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hselectedLower :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand chi x
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
            (4 * K * x / T) * (b - a) := hlowerRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hcoefficient : 0 ≤ 160 * (A : ℝ) * C * x := by positivity
  have hsourceNumerator :
      160 * (A : ℝ) * C * x * L ^ 2 ≤
        640 * (A : ℝ) * C * x * Q ^ 2 := by
    calc
      160 * (A : ℝ) * C * x * L ^ 2 ≤
          (160 * (A : ℝ) * C * x) * (4 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLsq hcoefficient
      _ = 640 * (A : ℝ) * C * x * Q ^ 2 := by ring
  constructor
  · have hfinal := hselectedUpper.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q] using hfinal
  · have hfinal := hselectedLower.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q, sub_eq_add_neg] using hfinal

theorem norm_dirichletExplicitFormulaKernel_leftEdge_le
    {x t : ℝ} (hx : 2 ≤ x) :
    ‖dirichletExplicitFormulaKernel x
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
      6 / (|t| + 1) := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  have hxpos : 0 < x := by linarith
  have hxone : (1 : ℝ) ≤ x := by linarith
  have hs : s ≠ 0 := by
    intro hsZero
    have hre := congrArg Complex.re hsZero
    norm_num [s] at hre
  rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by rfl,
    dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxpos hs,
    norm_div]
  have hpow : x ^ (-1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hxone (by norm_num)
  have hnum : ‖(x : ℂ) ^ s - 1‖ ≤ 2 := by
    calc
      ‖(x : ℂ) ^ s - 1‖ ≤ ‖(x : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = x ^ (-1 / 2 : ℝ) + 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp [s]
      _ ≤ 2 := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ ‖s‖ := by
    calc
      (1 / 2 : ℝ) = |s.re| := by norm_num [s]
      _ ≤ ‖s‖ := Complex.abs_re_le_norm s
  have htNorm : |t| ≤ ‖s‖ := by
    calc
      |t| = |s.im| := by simp [s]
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hscale : |t| + 1 ≤ 3 * ‖s‖ := by nlinarith
  have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hheightPos : 0 < |t| + 1 := by linarith [abs_nonneg t]
  calc
    ‖(x : ℂ) ^ s - 1‖ / ‖s‖ ≤ 2 / ‖s‖ :=
      div_le_div_of_nonneg_right hnum hsNormPos.le
    _ ≤ 6 / (|t| + 1) := by
      apply (div_le_div_iff₀ hsNormPos hheightPos).2
      nlinarith

theorem integral_inv_abs_add_one_neg_eq
    {U : ℝ} (hU : 0 ≤ U) :
    (∫ t in -U..U, (|t| + 1)⁻¹) =
      2 * Real.log (U + 1) := by
  let w : ℝ → ℝ := fun t => (|t| + 1)⁻¹
  have hwContinuous : Continuous w := by
    dsimp [w]
    exact (continuous_abs.add continuous_const).inv₀ (fun t => by
      have ht : 0 < |t| + 1 := by linarith [abs_nonneg t]
      exact ht.ne')
  have hpos : (∫ t in 0..U, w t) = Real.log (U + 1) := by
    rw [intervalIntegral.integral_congr (f := w)
      (g := fun t : ℝ => (t + 1)⁻¹)]
    · rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹) 1,
        integral_inv_of_pos (by norm_num) (by linarith)]
      simp
    · intro t ht
      rw [uIcc_of_le hU] at ht
      simp [w, abs_of_nonneg ht.1]
  have hneg : (∫ t in -U..0, w t) = ∫ t in 0..U, w t := by
    calc
      (∫ t in -U..0, w t) = ∫ t in 0..U, w (-t) := by
        symm
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg
          (a := 0) (b := U) w
      _ = ∫ t in 0..U, w t := by
        apply intervalIntegral.integral_congr
        intro t _ht
        simp [w]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hwContinuous.intervalIntegrable (-U) 0)
      (hwContinuous.intervalIntegrable 0 U),
    hneg, hpos]
  ring

theorem norm_intervalIntegral_dirichletExplicitFormulaIntegrand_leftEdge_le
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U K : ℝ} (hx : 2 ≤ x) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hIntegrable : IntervalIntegrable
      (fun t : ℝ => dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
      MeasureTheory.volume (-U) U)
    (hLogDeriv : ∀ t ∈ Set.Icc (-U) U,
      ‖logDeriv (DirichletCharacter.LFunction chi)
        (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤ K) :
    ‖∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
      12 * K * Real.log (U + 1) := by
  let w : ℝ → ℝ := fun t => (|t| + 1)⁻¹
  let g : ℝ → ℝ := fun t => 6 * K * w t
  have hab : -U ≤ U := by linarith
  have hwContinuous : Continuous w := by
    dsimp [w]
    exact (continuous_abs.add continuous_const).inv₀ (fun t => by
      have ht : 0 < |t| + 1 := by linarith [abs_nonneg t]
      exact ht.ne')
  have hgIntegrable : IntervalIntegrable g volume (-U) U :=
    (continuous_const.mul hwContinuous).intervalIntegrable _ _
  have hpoint : ∀ t ∈ Icc (-U) U,
      ‖dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ g t := by
    intro t ht
    have hlog := hLogDeriv t ht
    have hkernel := norm_dirichletExplicitFormulaKernel_leftEdge_le
      (x := x) (t := t) hx
    rw [dirichletExplicitFormulaIntegrand, norm_mul, norm_neg]
    calc
      ‖logDeriv (DirichletCharacter.LFunction chi)
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ *
          ‖dirichletExplicitFormulaKernel x
            (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        K * (6 / (|t| + 1)) :=
          mul_le_mul hlog hkernel (norm_nonneg _) hK
      _ = g t := by simp [g, w, div_eq_mul_inv]; ring
  calc
    ‖∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        ∫ t in -U..U,
          ‖dirichletExplicitFormulaIntegrand chi x
            (((-1 / 2 : ℝ) : ℂ) + t * I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in -U..U, g t :=
      intervalIntegral.integral_mono_on hab hIntegrable.norm
        hgIntegrable hpoint
    _ = 12 * K * Real.log (U + 1) := by
      rw [show (∫ t in -U..U, g t) =
          6 * K * ∫ t in -U..U, (|t| + 1)⁻¹ by
        simp only [g, w, intervalIntegral.integral_const_mul],
        integral_inv_abs_add_one_neg_eq hU]
      ring

theorem intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_horizontal
    {C : ℕ} (hC : 2 ≤ C) {T U : ℝ} (hT : 2 ≤ T)
    (hU : U ∈ Icc T (T + 1))
    (hclear : ∀ rho : ℂ,
      (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) rho = 0 →
          (1 / ((C : ℝ) * Real.log (T + 2)) ≤ |U - rho.im|) ∧
          (1 / ((C : ℝ) * Real.log (T + 2)) ≤ |U + rho.im|))
    {x : ℝ} (_hx : 2 ≤ x) :
    IntervalIntegrable
        (fun sigma : ℝ => dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x ((sigma : ℂ) + U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) ∧
      IntervalIntegrable
        (fun sigma : ℝ => dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x ((sigma : ℂ) - U * I))
        volume (-1 / 2) (1 + 1 / Real.log x) := by
  let L : ℝ := Real.log (T + 2)
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_riemannZetaHorizontalLogScale hT
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hdelta : 0 < delta :=
    one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hUpos : 0 < U := by linarith [hT, hU.1]
  have hupperOne : ∀ sigma : ℝ, ((sigma : ℂ) + U * I) ≠ 1 := by
    intro sigma hs
    have him := congrArg Complex.im hs
    simp at him
    linarith
  have hlowerOne : ∀ sigma : ℝ, ((sigma : ℂ) - U * I) ≠ 1 := by
    intro sigma hs
    have him := congrArg Complex.im hs
    simp at him
    linarith
  have hupperNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
        ((sigma : ℂ) + U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) + U * I)
      (Or.inl (hupperOne sigma)) hsZero).1
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hlowerNonzero : ∀ sigma : ℝ,
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)
        ((sigma : ℂ) - U * I) ≠ 0 := by
    intro sigma hsZero
    have hc := (hclear ((sigma : ℂ) - U * I)
      (Or.inl (hlowerOne sigma)) hsZero).2
    have hfalse : delta ≤ 0 := by simpa [delta, L] using hc
    linarith
  have hupperPath : Continuous (fun sigma : ℝ => (sigma : ℂ) + U * I) :=
    Complex.continuous_ofReal.add continuous_const
  have hlowerPath : Continuous (fun sigma : ℝ => (sigma : ℂ) - U * I) :=
    Complex.continuous_ofReal.sub continuous_const
  have hupperContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x
        ((sigma : ℂ) + U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x (hupperOne sigma) (hupperNonzero sigma)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) + U * I) hupperPath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x ∘
          fun r : ℝ => (r : ℂ) + U * I) sigma
    exact hcomp
  have hlowerContinuous : Continuous (fun sigma : ℝ =>
      dirichletExplicitFormulaIntegrand (1 : DirichletCharacter ℂ 1) x
        ((sigma : ℂ) - U * I)) := by
    rw [continuous_iff_continuousAt]
    intro sigma
    have hdiff :=
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x (hlowerOne sigma) (hlowerNonzero sigma)
    have hcomp := hdiff.continuousAt.comp
      (f := fun r : ℝ => (r : ℂ) - U * I) hlowerPath.continuousAt
    change ContinuousAt
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x ∘
          fun r : ℝ => (r : ℂ) - U * I) sigma
    exact hcomp
  exact ⟨hupperContinuous.intervalIntegrable _ _,
    hlowerContinuous.intervalIntegrable _ _⟩

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
            U ∈ Set.Icc T (T + 1) →
              ‖∫ t in -U..U,
                  dirichletExplicitFormulaIntegrand chi x
                    (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
                720 * (A : ℝ) * x *
                  Real.log ((q : ℝ) * x) ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_primitive_leftEdge_le
  refine ⟨A, hA, ?_⟩
  intro q _ hq chi hchi x T U hT hTx hU
  let L : ℝ := Real.log ((q : ℝ) * (U + 2))
  let R : ℝ := Real.log (U + 1)
  let Q : ℝ := Real.log ((q : ℝ) * x)
  let K : ℝ := 10 * (A : ℝ) * L
  have hx : 2 ≤ x := hT.trans hTx
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hqOne : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqTwo : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := zero_le_one.trans hqOne
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hL0 : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    nlinarith [mul_le_mul hqOne
      (show (1 : ℝ) ≤ U + 2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 1) hq0]
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_primitive_leftEdge
      hq chi hchi x U
  have hlogBound : ∀ t ∈ Icc (-U) U,
      ‖logDeriv (DirichletCharacter.LFunction chi)
        (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ K := by
    intro t ht
    have htAbs : |t| ≤ U := abs_le.mpr ht
    have hargPos : 0 < (q : ℝ) * (|t| + 2) := by positivity
    have harg : (q : ℝ) * (|t| + 2) ≤ (q : ℝ) * (U + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0
    have hlog : Real.log ((q : ℝ) * (|t| + 2)) ≤ L := by
      dsimp [L]
      exact Real.log_le_log hargPos harg
    have hp := hpointwise q hq chi hchi t
    calc
      _ ≤ 10 * (A : ℝ) * Real.log ((q : ℝ) * (|t| + 2)) := hp
      _ ≤ 10 * (A : ℝ) * L := by gcongr
      _ = K := rfl
  have hraw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_leftEdge_le
      chi hx hU0 hK0 hintegrable hlogBound
  have hxpos : 0 < x := by linarith
  have hxPlusThree : x + 3 ≤ x ^ 3 := by
    have hxSq : (3 : ℝ) ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (show (0 : ℝ) ≤ x + 2 by linarith)]
    have hmul : 0 ≤ x * (x ^ 2 - 3) :=
      mul_nonneg hxpos.le (sub_nonneg.mpr hxSq)
    nlinarith
  have hxPlusTwo : x + 2 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx)
      (show (0 : ℝ) ≤ x + 1 by linarith)]
  have hqSq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hqOne)]
  have hqCubeStep : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
    have hmul : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) - 1) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hqOne)
    nlinarith
  have hqCube : (q : ℝ) ≤ (q : ℝ) ^ 3 := hqSq.trans hqCubeStep
  have hUxOne : U ≤ x + 1 := by
    calc
      U ≤ T + 1 := hU.2
      _ ≤ x + 1 := by linarith
  have hleftArg : (q : ℝ) * (U + 2) ≤
      ((q : ℝ) * x) ^ 3 := by
    calc
      (q : ℝ) * (U + 2) ≤ (q : ℝ) * (x + 3) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hq0
      _ ≤ (q : ℝ) * x ^ 3 :=
        mul_le_mul_of_nonneg_left hxPlusThree hq0
      _ ≤ (q : ℝ) ^ 3 * x ^ 3 :=
        mul_le_mul_of_nonneg_right hqCube (by positivity)
      _ = ((q : ℝ) * x) ^ 3 := by ring
  have hrightArg : U + 1 ≤ ((q : ℝ) * x) ^ 2 := by
    have hxqx : x ≤ (q : ℝ) * x := by
      calc
        x = 1 * x := by ring
        _ ≤ (q : ℝ) * x := mul_le_mul_of_nonneg_right hqOne hxpos.le
    calc
      U + 1 ≤ x + 2 := by linarith
      _ ≤ x ^ 2 := hxPlusTwo
      _ ≤ ((q : ℝ) * x) ^ 2 := pow_le_pow_left₀ hxpos.le hxqx 2
  have hqxFour : (4 : ℝ) ≤ (q : ℝ) * x := by
    nlinarith [mul_le_mul hqTwo hx (by norm_num : (0 : ℝ) ≤ 2) hq0]
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact Real.log_nonneg (by linarith)
  have hLQ : L ≤ 3 * Q := by
    calc
      L = Real.log ((q : ℝ) * (U + 2)) := rfl
      _ ≤ Real.log (((q : ℝ) * x) ^ 3) :=
        Real.log_le_log (by positivity) hleftArg
      _ = 3 * Q := by rw [Real.log_pow]; simp [Q]
  have hRQ : R ≤ 2 * Q := by
    calc
      R = Real.log (U + 1) := rfl
      _ ≤ Real.log (((q : ℝ) * x) ^ 2) :=
        Real.log_le_log (by linarith) hrightArg
      _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
  have hLR : L * R ≤ 6 * Q ^ 2 := by
    calc
      L * R ≤ (3 * Q) * (2 * Q) :=
        mul_le_mul hLQ hRQ hR0 (by positivity)
      _ = 6 * Q ^ 2 := by ring
  have hsource :
      ‖∫ t in -U..U, dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        720 * (A : ℝ) * Q ^ 2 := by
    calc
      _ ≤ 12 * K * R := by simpa [R] using hraw
      _ = (120 * (A : ℝ)) * (L * R) := by simp [K]; ring
      _ ≤ (120 * (A : ℝ)) * (6 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      _ = 720 * (A : ℝ) * Q ^ 2 := by ring
  have hTpos : 0 < T := by linarith
  have hratio : (1 : ℝ) ≤ x / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  calc
    _ ≤ 720 * (A : ℝ) * Q ^ 2 := hsource
    _ ≤ (720 * (A : ℝ) * Q ^ 2) * (x / T) :=
      le_mul_of_one_le_right (by positivity) hratio
    _ = 720 * (A : ℝ) * x *
        Real.log ((q : ℝ) * x) ^ 2 / T := by simp [Q]; ring

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_leftEdge_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
        U ∈ Set.Icc T (T + 1) →
          ‖∫ t in -U..U,
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                  (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
            720 * (A : ℝ) * x * Real.log x ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_modOne_leftEdge_le
  refine ⟨A, hA, ?_⟩
  intro x T U hT hTx hU
  let L : ℝ := Real.log (U + 2)
  let R : ℝ := Real.log (U + 1)
  let Q : ℝ := Real.log x
  let K : ℝ := 10 * (A : ℝ) * L
  have hx : 2 ≤ x := hT.trans hTx
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact Real.log_nonneg (by linarith)
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact Real.log_nonneg (by linarith)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_leftEdge x U
  have hlogBound : ∀ t ∈ Icc (-U) U,
      ‖logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1))
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ K := by
    intro t ht
    have htAbs : |t| ≤ U := abs_le.mpr ht
    have hlog : Real.log (|t| + 2) ≤ L := by
      dsimp [L]
      exact Real.log_le_log (by positivity) (by linarith)
    have hp := hpointwise t
    calc
      _ ≤ 10 * (A : ℝ) * Real.log (|t| + 2) := hp
      _ ≤ 10 * (A : ℝ) * L := by gcongr
      _ = K := rfl
  have hraw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_leftEdge_le
      (1 : DirichletCharacter ℂ 1) hx hU0 hK0 hintegrable hlogBound
  have hxpos : 0 < x := by linarith
  have hxPlusThree : x + 3 ≤ x ^ 3 := by
    have hxSq : (3 : ℝ) ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (show (0 : ℝ) ≤ x + 2 by linarith)]
    have hmul : 0 ≤ x * (x ^ 2 - 3) :=
      mul_nonneg hxpos.le (sub_nonneg.mpr hxSq)
    nlinarith
  have hxPlusTwo : x + 2 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx)
      (show (0 : ℝ) ≤ x + 1 by linarith)]
  have hUxOne : U ≤ x + 1 := by
    calc
      U ≤ T + 1 := hU.2
      _ ≤ x + 1 := by linarith
  have hleftArg : U + 2 ≤ x ^ 3 :=
    (by linarith : U + 2 ≤ x + 3).trans hxPlusThree
  have hrightArg : U + 1 ≤ x ^ 2 :=
    (by linarith : U + 1 ≤ x + 2).trans hxPlusTwo
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact Real.log_nonneg (by linarith)
  have hLQ : L ≤ 3 * Q := by
    calc
      L = Real.log (U + 2) := rfl
      _ ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith) hleftArg
      _ = 3 * Q := by rw [Real.log_pow]; simp [Q]
  have hRQ : R ≤ 2 * Q := by
    calc
      R = Real.log (U + 1) := rfl
      _ ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) hrightArg
      _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
  have hLR : L * R ≤ 6 * Q ^ 2 := by
    calc
      L * R ≤ (3 * Q) * (2 * Q) :=
        mul_le_mul hLQ hRQ hR0 (by positivity)
      _ = 6 * Q ^ 2 := by ring
  have hsource :
      ‖∫ t in -U..U,
          dirichletExplicitFormulaIntegrand
            (1 : DirichletCharacter ℂ 1) x
              (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        720 * (A : ℝ) * Q ^ 2 := by
    calc
      _ ≤ 12 * K * R := by simpa [R] using hraw
      _ = (120 * (A : ℝ)) * (L * R) := by simp [K]; ring
      _ ≤ (120 * (A : ℝ)) * (6 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
      _ = 720 * (A : ℝ) * Q ^ 2 := by ring
  have hTpos : 0 < T := by linarith
  have hratio : (1 : ℝ) ≤ x / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  calc
    _ ≤ 720 * (A : ℝ) * Q ^ 2 := hsource
    _ ≤ (720 * (A : ℝ) * Q ^ 2) * (x / T) :=
      le_mul_of_one_le_right (by positivity) hratio
    _ = 720 * (A : ℝ) * x * Real.log x ^ 2 / T := by simp [Q]; ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem log_riemannZetaSelectedHeightScale_le_two_mul
    {T U : ℝ} (hT : 2 ≤ T) (hU : U ∈ Icc T (T + 1)) :
    Real.log (|U| + 2) ≤ 2 * Real.log (T + 2) := by
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hheight : U + 2 ≤ (T + 2) ^ 2 := by
    nlinarith [hU.2, sq_nonneg T]
  calc
    Real.log (|U| + 2) ≤ Real.log ((T + 2) ^ 2) := by
      rw [abs_of_nonneg hU0]
      exact Real.log_le_log (by linarith) hheight
    _ = 2 * Real.log (T + 2) := by
      rw [Real.log_pow]
      norm_num

theorem exists_nat_norm_logDeriv_LFunction_modOne_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (T U sigma : ℝ), 2 ≤ T →
          U ∈ Icc T (T + 1) →
            -1 ≤ sigma → sigma ≤ 3 →
              (∀ rho : ℂ,
                (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
                  DirichletCharacter.LFunction
                      (1 : DirichletCharacter ℂ 1) rho = 0 →
                    (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                      |U - rho.im|) ∧
                    (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                      |U + rho.im|)) →
                ‖logDeriv (DirichletCharacter.LFunction
                    (1 : DirichletCharacter ℂ 1))
                    ((sigma : ℂ) + U * I)‖ ≤
                  10 * (A : ℝ) * C * Real.log (T + 2) ^ 2 ∧
                ‖logDeriv (DirichletCharacter.LFunction
                    (1 : DirichletCharacter ℂ 1))
                    ((sigma : ℂ) - U * I)‖ ≤
                  10 * (A : ℝ) * C * Real.log (T + 2) ^ 2 := by
  obtain ⟨Af, hAf, hfixed⟩ :=
    exists_nat_norm_logDeriv_riemannZeta₁_sub_radiusSix_divisor_finsum_le
  obtain ⟨Ad, _hAd, hmass⟩ :=
    exists_nat_finsum_divisor_riemannZeta₁_radiusSix_le
  let A := max Af Ad
  refine ⟨A, hAf.trans (Nat.le_max_left Af Ad), ?_⟩
  intro C hC T U sigma hT hU hsigmaLower hsigmaUpper hclear
  let L : ℝ := Real.log (T + 2)
  let delta : ℝ := 1 / ((C : ℝ) * L)
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_riemannZetaHorizontalLogScale hT
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hCreal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hdelta : 0 < delta :=
    one_div_pos.mpr (mul_pos (by linarith) (by linarith))
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have hheightLog : Real.log (|U| + 2) ≤ 2 * L := by
    simpa [L] using log_riemannZetaSelectedHeightScale_le_two_mul hT hU
  have hAfA : Af ≤ A := Nat.le_max_left Af Ad
  have hAdA : Ad ≤ A := Nat.le_max_right Af Ad
  have hAfAReal : (Af : ℝ) ≤ A := by exact_mod_cast hAfA
  have hAdAReal : (Ad : ℝ) ≤ A := by exact_mod_cast hAdA
  have hA37 : 37 ≤ A := hAf.trans hAfA
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hbound : ∀ (t : ℝ), |t| = U →
      (∀ rho : ℂ, riemannZeta rho = 0 → rho ≠ 1 →
        delta ≤ |t - rho.im|) →
      ∀ (r : ℝ), -1 ≤ r → r ≤ 3 →
        ‖logDeriv riemannZeta ((r : ℂ) + t * I)‖ ≤
          10 * (A : ℝ) * C * L ^ 2 := by
    intro t htAbs hclearSigned r hrLower hrUpper
    let s : ℂ := (r : ℂ) + t * I
    let D : ℂ → ℤ := MeromorphicOn.divisor riemannZeta₁
      (closedBall ((2 : ℂ) + t * I) 6)
    have hlogt : Real.log (|t| + 2) ≤ 2 * L := by
      simpa [htAbs, abs_of_nonneg hU0] using hheightLog
    have hlogt0 : 0 ≤ Real.log (|t| + 2) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    have hsDisk : s ∈ closedBall ((2 : ℂ) + t * I) 3 := by
      rw [mem_closedBall, Complex.dist_eq]
      have hsSub : s - ((2 : ℂ) + t * I) = ((r - 2 : ℝ) : ℂ) := by
        dsimp [s]
        push_cast
        ring
      rw [hsSub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · linarith
      · linarith
    have hsOne : s ≠ 1 := by
      intro hsEq
      have ht0 : 0 < |t| := by
        rw [htAbs]
        linarith [hT, hU.1]
      exact (abs_pos.mp ht0) (by simpa [s] using congrArg Complex.im hsEq)
    have hsZeta : riemannZeta s ≠ 0 := by
      intro hsZero
      have hsep := hclearSigned s hsZero hsOne
      have hsim : s.im = t := by simp [s]
      rw [hsim, sub_self, abs_zero] at hsep
      linarith
    have hsZetaOne : riemannZeta₁ s ≠ 0 := by
      intro hsZero
      have hfactor := riemannZeta_eq_inv_sub_mul hsOne
      rw [hsZero, mul_zero] at hfactor
      exact hsZeta hfactor
    have hresidual0 := hfixed t s hsDisk hsZetaOne
    have hprodResidual :
        (Af : ℝ) * Real.log (|t| + 2) ≤ (A : ℝ) * (2 * L) :=
      mul_le_mul hAfAReal hlogt hlogt0 hA0
    have hresidual :
        ‖logDeriv riemannZeta₁ s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
          32 * (A : ℝ) * L / 3 := by
      calc
        _ ≤ 16 * ((Af : ℝ) * Real.log (|t| + 2)) / 3 := by
          simpa [D] using hresidual0
        _ ≤ 16 * ((A : ℝ) * (2 * L)) / 3 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprodResidual (by norm_num))
            (by norm_num)
        _ = 32 * (A : ℝ) * L / 3 := by ring
    have hDfinite : D.support.Finite := by
      simpa [D] using divisor_riemannZeta₁_closedBall_support_finite
        ((2 : ℂ) + t * I) 6
    have hDnonneg : 0 ≤ D := by
      intro rho
      exact (divisor_riemannZeta₁_nonneg
        (closedBall ((2 : ℂ) + t * I) 6)) rho
    have hDsep : ∀ rho ∈ D.support, delta ≤ ‖s - rho‖ := by
      intro rho hrho
      have hrhoDisk : rho ∈ closedBall ((2 : ℂ) + t * I) 6 :=
        (MeromorphicOn.divisor riemannZeta₁
          (closedBall ((2 : ℂ) + t * I) 6)).supportWithinDomain
            (by simpa [D] using hrho)
      have hrhoReg : riemannZeta₁ rho = 0 :=
        (mem_support_divisor_riemannZeta₁_iff hrhoDisk).1
          (by simpa [D] using hrho)
      have hrhoOne : rho ≠ 1 := by
        intro h
        subst rho
        rw [riemannZeta₁_one] at hrhoReg
        exact one_ne_zero hrhoReg
      have hrhoZero : riemannZeta rho = 0 := by
        have hfactor := riemannZeta_eq_inv_sub_mul hrhoOne
        rw [hrhoReg, mul_zero] at hfactor
        exact hfactor
      calc
        delta ≤ |t - rho.im| := hclearSigned rho hrhoZero hrhoOne
        _ = |(s - rho).im| := by simp [s]
        _ ≤ ‖s - rho‖ := Complex.abs_im_le_norm _
    have hsum0 := norm_finsum_intCast_div_sub_le
      D hDfinite hDnonneg hdelta hDsep
    have hmass0 := hmass t
    have hprodMass :
        (Ad : ℝ) * Real.log (|t| + 2) ≤ (A : ℝ) * (2 * L) :=
      mul_le_mul hAdAReal hlogt hlogt0 hA0
    have hmassBound : ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) ≤
        4 * (A : ℝ) * L := by
      calc
        _ ≤ 2 * (Ad : ℝ) * Real.log (|t| + 2) := by
          simpa [D] using hmass0
        _ ≤ 2 * ((A : ℝ) * (2 * L)) := by nlinarith
        _ = 4 * (A : ℝ) * L := by ring
    have hsum : ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ ≤
        4 * (A : ℝ) * C * L ^ 2 := by
      calc
        _ ≤ ((∑ᶠ rho : ℂ, D rho : ℤ) : ℝ) / delta := hsum0
        _ ≤ (4 * (A : ℝ) * L) / delta :=
          div_le_div_of_nonneg_right hmassBound hdelta.le
        _ = 4 * (A : ℝ) * C * L ^ 2 := by
          dsimp [delta]
          field_simp
    have hTnorm : 2 ≤ ‖s - 1‖ := by
      calc
        2 ≤ |t| := by simpa [htAbs] using hT.trans hU.1
        _ = |(s - 1).im| := by simp [s]
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
    have hpole : ‖(s - 1)⁻¹‖ ≤ 1 / 2 := by
      rw [norm_inv]
      simpa [one_div] using
        one_div_le_one_div_of_le (by norm_num) hTnorm
    have hrelation :=
      neg_logDeriv_riemannZeta_eq_pole_sub_regularized_of_ne_zero
        s hsOne hsZeta
    have hCLtwo : (2 : ℝ) ≤ (C : ℝ) * L := by
      nlinarith [mul_le_mul hCreal hLone
        (by norm_num : (0 : ℝ) ≤ 1) hC0]
    have hAL0 : 0 ≤ (A : ℝ) * L := mul_nonneg hA0 hL0
    have hscaleProduct : 2 * ((A : ℝ) * L) ≤
        ((C : ℝ) * L) * ((A : ℝ) * L) :=
      mul_le_mul_of_nonneg_right hCLtwo hAL0
    have hhalf : (1 / 2 : ℝ) ≤
        (2 / 3) * (A : ℝ) * C * L ^ 2 := by
      have hAreal : (37 : ℝ) ≤ A := by exact_mod_cast hA37
      nlinarith [mul_le_mul hCreal hLone
        (by norm_num : (0 : ℝ) ≤ 1) hC0]
    have hregularTotal : ‖logDeriv riemannZeta₁ s‖ ≤
        ‖logDeriv riemannZeta₁ s -
          ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
        ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by
      calc
        ‖logDeriv riemannZeta₁ s‖ =
            ‖(logDeriv riemannZeta₁ s -
                ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)) +
              ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    calc
      ‖logDeriv riemannZeta s‖ =
          ‖logDeriv riemannZeta₁ s - (s - 1)⁻¹‖ := by
        have heq : logDeriv riemannZeta s =
            logDeriv riemannZeta₁ s - (s - 1)⁻¹ := by
          linear_combination -hrelation
        rw [heq]
      _ ≤ ‖logDeriv riemannZeta₁ s‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
      _ ≤ (‖logDeriv riemannZeta₁ s -
            ∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖ +
          ‖∑ᶠ rho : ℂ, (D rho : ℂ) / (s - rho)‖) +
            ‖(s - 1)⁻¹‖ := add_le_add hregularTotal le_rfl
      _ ≤ 32 * (A : ℝ) * L / 3 +
          4 * (A : ℝ) * C * L ^ 2 + 1 / 2 :=
        add_le_add (add_le_add hresidual hsum) hpole
      _ ≤ 10 * (A : ℝ) * C * L ^ 2 := by
        nlinarith [hscaleProduct, hhalf]
  constructor
  · have hu := hbound U (abs_of_nonneg hU0)
        (fun rho hrho hrhoOne =>
          (hclear rho (Or.inl hrhoOne) (by simpa using hrho)).1)
        sigma hsigmaLower hsigmaUpper
    simpa [L, DirichletCharacter.LFunction_modOne_eq] using hu
  · have hl := hbound (-U) (by rw [abs_neg, abs_of_nonneg hU0])
        (fun rho hrho hrhoOne => by
          have hc :=
            (hclear rho (Or.inl hrhoOne) (by simpa using hrho)).2
          convert hc using 1
          rw [show -U - rho.im = -(U + rho.im) by ring, abs_neg])
        sigma hsigmaLower hsigmaUpper
    simpa [L, sub_eq_add_neg, DirichletCharacter.LFunction_modOne_eq]
      using hl

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
open scoped Interval

theorem
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_horizontal_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ C : ℕ, 2 ≤ C →
        ∀ (x T U : ℝ), 2 ≤ T → T ≤ x →
          U ∈ Icc T (T + 1) →
            (∀ rho : ℂ,
              (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
                DirichletCharacter.LFunction
                    (1 : DirichletCharacter ℂ 1) rho = 0 →
                  (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                    |U - rho.im|) ∧
                  (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                    |U + rho.im|)) →
              ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                  dirichletExplicitFormulaIntegrand
                    (1 : DirichletCharacter ℂ 1) x
                    ((sigma : ℂ) + U * I)‖ ≤
                640 * (A : ℝ) * C * x * Real.log x ^ 2 / T ∧
              ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
                  dirichletExplicitFormulaIntegrand
                    (1 : DirichletCharacter ℂ 1) x
                    ((sigma : ℂ) - U * I)‖ ≤
                640 * (A : ℝ) * C * x * Real.log x ^ 2 / T := by
  obtain ⟨A, hA, hpointwise⟩ :=
    exists_nat_norm_logDeriv_LFunction_modOne_horizontal_le
  refine ⟨A, hA, ?_⟩
  intro C hC x T U hT hTx hU hclear
  let a : ℝ := -1 / 2
  let b : ℝ := 1 + 1 / Real.log x
  let L : ℝ := Real.log (T + 2)
  let Q : ℝ := Real.log x
  let K : ℝ := 10 * (A : ℝ) * C * L ^ 2
  have hx : 2 ≤ x := hT.trans hTx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [one_div_pos.mpr hlogx]
  have hlogHalf : (1 / 2 : ℝ) < Real.log x := by
    have hlogTwo : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num) hx
    nlinarith [Real.log_two_gt_d9]
  have hinvLog : 1 / Real.log x ≤ 2 := by
    apply (div_le_iff₀ hlogx).2
    nlinarith
  have hbThree : b ≤ 3 := by dsimp [b]; linarith
  have hlength : b - a ≤ 4 := by dsimp [a]; linarith
  have hTpos : 0 < T := by linarith
  have hU0 : 0 ≤ U := by linarith [hT, hU.1]
  have htUpper : T ≤ |U| := by
    simpa [abs_of_nonneg hU0] using hU.1
  have htLower : T ≤ |-U| := by simpa [abs_neg] using htUpper
  have hLone : (1 : ℝ) ≤ L := by
    simpa [L] using one_le_riemannZetaHorizontalLogScale hT
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hintegrable :=
    intervalIntegrable_dirichletExplicitFormulaIntegrand_modOne_horizontal
      hC hT hU hclear hx
  have hupperLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1)) ((r : ℂ) + U * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L] using hp.1
  have hlowerLog : ∀ r ∈ Icc a b,
      ‖logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ 1))
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤ K := by
    intro r hr
    have hp := hpointwise C hC T U r hT hU
      (by dsimp [a] at hr; linarith [hr.1])
      (hr.2.trans hbThree) hclear
    simpa [K, L, sub_eq_add_neg] using hp.2
  have hlowerIntegrable : IntervalIntegrable
      (fun r : ℝ => dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ 1) x
          ((r : ℂ) + ((-U : ℝ) : ℂ) * I)) volume a b := by
    simpa [a, b, sub_eq_add_neg] using hintegrable.2
  have hupperRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      (1 : DirichletCharacter ℂ 1)
      (x := x) (a := a) (b := b) (t := U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htUpper hK0
      (by simpa [a, b] using hintegrable.1) hupperLog
  have hlowerRaw :=
    norm_intervalIntegral_dirichletExplicitFormulaIntegrand_horizontal_le
      (1 : DirichletCharacter ℂ 1)
      (x := x) (a := a) (b := b) (t := -U) (T := T) (K := K)
      hx hab (by simp [b]) hTpos htLower hK0 hlowerIntegrable hlowerLog
  have hL0 : 0 ≤ L := zero_le_one.trans hLone
  have hargPos : 0 < T + 2 := by linarith
  have harg : T + 2 ≤ x ^ 2 := by
    have hxpoly : x + 2 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (by linarith : 0 ≤ x + 1)]
    nlinarith
  have hLQ : L ≤ 2 * Q := by
    calc
      L = Real.log (T + 2) := rfl
      _ ≤ Real.log (x ^ 2) := Real.log_le_log hargPos harg
      _ = 2 * Q := by rw [Real.log_pow]; simp [Q]
  have hLsq : L ^ 2 ≤ 4 * Q ^ 2 := by
    calc
      L ^ 2 ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ hL0 hLQ 2
      _ = 4 * Q ^ 2 := by ring
  have hselectedUpper :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x ((r : ℂ) + U * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      _ ≤ (4 * K * x / T) * (b - a) := hupperRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hselectedLower :
      ‖∫ r in a..b, dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ 1) x
            ((r : ℂ) + ((-U : ℝ) : ℂ) * I)‖ ≤
        160 * (A : ℝ) * C * x * L ^ 2 / T := by
    calc
      _ ≤ (4 * K * x / T) * (b - a) := hlowerRaw
      _ ≤ (4 * K * x / T) * 4 :=
        mul_le_mul_of_nonneg_left hlength (by positivity)
      _ = 160 * (A : ℝ) * C * x * L ^ 2 / T := by
        simp [K]
        ring
  have hcoefficient : 0 ≤ 160 * (A : ℝ) * C * x := by positivity
  have hsourceNumerator :
      160 * (A : ℝ) * C * x * L ^ 2 ≤
        640 * (A : ℝ) * C * x * Q ^ 2 := by
    calc
      _ ≤ (160 * (A : ℝ) * C * x) * (4 * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hLsq hcoefficient
      _ = 640 * (A : ℝ) * C * x * Q ^ 2 := by ring
  constructor
  · have hfinal := hselectedUpper.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q] using hfinal
  · have hfinal := hselectedLower.trans
      (div_le_div_of_nonneg_right hsourceNumerator hTpos.le)
    simpa [a, b, L, Q, sub_eq_add_neg] using hfinal

theorem
    exists_nat_norm_dirichletExplicitFormulaNormalizedRightEdge_sub_mainZeroTerms_le :
    ∃ A : ℕ, 37 ≤ A ∧
      ∃ C : ℕ, 2 ≤ C ∧
        ∀ (q : ℕ) [NeZero q]
          (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
            ∀ T : ℝ, 2 ≤ T →
              ∃ U : ℝ, U ∈ Set.Icc T (T + 1) ∧
                (∀ rho : ℂ,
                  (rho ≠ 1 ∨ chi ≠ 1) →
                    DirichletCharacter.LFunction chi rho = 0 →
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U - rho.im|) ∧
                      (1 / ((C : ℝ) *
                          Real.log ((q : ℝ) * (T + 2))) ≤
                        |U + rho.im|)) ∧
                ∀ x : ℝ, T ≤ x →
                  ‖dirichletExplicitFormulaNormalizedRightEdge chi x U -
                      dirichletExplicitFormulaMainZeroTerms chi x T‖ ≤
                    1700 * (A : ℝ) * C *
                      dirichletExplicitFormulaErrorScale x q T := by
  obtain ⟨Aph, hAph, hprimitiveHorizontal⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_horizontal_le
  obtain ⟨Azh, hAzh, hzetaHorizontal⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_horizontal_le
  obtain ⟨Apl, hApl, hprimitiveLeft⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_primitive_leftEdge_le
  obtain ⟨Azl, hAzl, hzetaLeft⟩ :=
    exists_nat_norm_intervalIntegral_dirichletExplicitFormulaIntegrand_modOne_leftEdge_le
  obtain ⟨As, hAs, hshell⟩ :=
    exists_nat_norm_dirichletNontrivialZeroKernelSum_selected_sub_requested_le
  obtain ⟨C, hC, hselect⟩ :=
    exists_nat_guardedLFunctionZero_twoSided_clearance
  let A := Aph + Azh + Apl + Azl + As
  have hA : 37 ≤ A := by
    dsimp [A]
    omega
  have hAphA : Aph ≤ A := by dsimp [A]; omega
  have hAzhA : Azh ≤ A := by dsimp [A]; omega
  have hAplA : Apl ≤ A := by dsimp [A]; omega
  have hAzlA : Azl ≤ A := by dsimp [A]; omega
  have hAsA : As ≤ A := by dsimp [A]; omega
  refine ⟨A, hA, C, hC, ?_⟩
  intro q _ chi hchi T hT
  obtain ⟨U, hU, hclear⟩ := hselect q chi T hT
  refine ⟨U, hU, hclear, ?_⟩
  intro x hTx
  let E := dirichletExplicitFormulaErrorScale x q T
  have hx : 2 ≤ x := hT.trans hTx
  have hxone : 1 < x := one_lt_two.trans_le hx
  have hTpos : 0 < T := zero_lt_two.trans_le hT
  have hUpos : 0 < U := by linarith [hT, hU.1]
  have hCReal : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hCNonneg : (0 : ℝ) ≤ C := by linarith
  have hE : 0 ≤ E := by
    dsimp [E, dirichletExplicitFormulaErrorScale]
    positivity
  have hscaleWithC :
      ∀ (Ai : ℕ), Ai ≤ A → ∀ K : ℝ, 0 ≤ K →
        K * (Ai : ℝ) * C * E ≤ K * (A : ℝ) * C * E := by
    intro Ai hAi K hK
    apply mul_le_mul_of_nonneg_right _ hE
    apply mul_le_mul_of_nonneg_right _ hCNonneg
    apply mul_le_mul_of_nonneg_left _ hK
    exact_mod_cast hAi
  have hscaleWithoutC :
      ∀ (Ai : ℕ), Ai ≤ A → ∀ K : ℝ, 0 ≤ K →
        K * (Ai : ℝ) * E ≤ K * (A : ℝ) * E := by
    intro Ai hAi K hK
    apply mul_le_mul_of_nonneg_right _ hE
    apply mul_le_mul_of_nonneg_left _ hK
    exact_mod_cast hAi
  have hinside :
      ({pntCandidate |
        pntCandidate ∈ Complex.Rectangle
          ((((-1 / 2 : ℝ) : ℂ) - U * I))
          ((((1 + 1 / Real.log x : ℝ) : ℂ) + U * I)) ∧
         (((chi) = 1 ∧ pntCandidate = 1) ∨
           ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
             DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
        interior (Complex.Rectangle
          (((-1 / 2 : ℝ) : ℂ) - U * I)
          (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I)) := by
    convert
      dirichletExplicitFormulaCandidateSingularities_subset_interior_of_clearance
        chi 0 C hxone hT hU hC hclear using 1 <;> norm_num
  have hcontour :=
    dirichletExplicitFormulaNormalizedRightEdge_eq_sum_add_remainder
      chi hxone hUpos hinside
  have hcandidates :=
    sum_shallowCandidateContribution_eq_mainZeroTerms_add_correction_of_isPrimitive
      chi hchi x U hxone
  have hcorrection :=
    norm_dirichletExplicitFormulaShallowMainTermCorrection_le_four_mul_errorScale
      chi hT hTx
  have hshellRaw := hshell q chi hchi x T U hT hTx hU
  have hedgeBounds :
      (‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) + U * I)‖ ≤
          640 * (A : ℝ) * C * E) ∧
      (‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) - U * I)‖ ≤
          640 * (A : ℝ) * C * E) ∧
      ‖∫ t in -U..U,
          dirichletExplicitFormulaIntegrand chi x
            (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
        720 * (A : ℝ) * E := by
    by_cases hqOne : q = 1
    · subst q
      have hchiOne : chi = (1 : DirichletCharacter ℂ 1) :=
        Subsingleton.elim _ _
      subst chi
      have hclearOne : ∀ rho : ℂ,
          (rho ≠ 1 ∨ (1 : DirichletCharacter ℂ 1) ≠ 1) →
            DirichletCharacter.LFunction
                (1 : DirichletCharacter ℂ 1) rho = 0 →
              (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                |U - rho.im|) ∧
              (1 / ((C : ℝ) * Real.log (T + 2)) ≤
                |U + rho.im|) := by
        simpa using hclear
      have hh := hzetaHorizontal C hC x T U hT hTx hU hclearOne
      have hl := hzetaLeft x T U hT hTx hU
      have hhUpper :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                ((sigma : ℂ) + U * I)‖ ≤
            640 * (Azh : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Azh : ℝ) * C * x * Real.log x ^ 2 / T := hh.1
          _ = 640 * (Azh : ℝ) * C * E := by
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hhLower :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                ((sigma : ℂ) - U * I)‖ ≤
            640 * (Azh : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Azh : ℝ) * C * x * Real.log x ^ 2 / T := hh.2
          _ = 640 * (Azh : ℝ) * C * E := by
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hlBound :
          ‖∫ t in -U..U,
              dirichletExplicitFormulaIntegrand
                (1 : DirichletCharacter ℂ 1) x
                (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
            720 * (Azl : ℝ) * E := by
        calc
          _ ≤ 720 * (Azl : ℝ) * x * Real.log x ^ 2 / T := hl
          _ = 720 * (Azl : ℝ) * E := by
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      exact ⟨hhUpper.trans (hscaleWithC Azh hAzhA 640 (by norm_num)),
        hhLower.trans (hscaleWithC Azh hAzhA 640 (by norm_num)),
        hlBound.trans (hscaleWithoutC Azl hAzlA 720 (by norm_num))⟩
    · have hq : 1 < q := by
        have hqpos := Nat.pos_of_ne_zero (NeZero.ne q)
        omega
      have hh :=
        hprimitiveHorizontal C hC q hq chi hchi x T U hT hTx hU hclear
      have hl := hprimitiveLeft q hq chi hchi x T U hT hTx hU
      have hlogEq :
          Real.log ((q : ℝ) * x) = Real.log (x * (q : ℝ)) := by
        rw [mul_comm]
      have hhUpper :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand chi x
                ((sigma : ℂ) + U * I)‖ ≤
            640 * (Aph : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Aph : ℝ) * C * x *
              Real.log ((q : ℝ) * x) ^ 2 / T := hh.1
          _ = 640 * (Aph : ℝ) * C * E := by
            rw [hlogEq]
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hhLower :
          ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
              dirichletExplicitFormulaIntegrand chi x
                ((sigma : ℂ) - U * I)‖ ≤
            640 * (Aph : ℝ) * C * E := by
        calc
          _ ≤ 640 * (Aph : ℝ) * C * x *
              Real.log ((q : ℝ) * x) ^ 2 / T := hh.2
          _ = 640 * (Aph : ℝ) * C * E := by
            rw [hlogEq]
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      have hlBound :
          ‖∫ t in -U..U,
              dirichletExplicitFormulaIntegrand chi x
                (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
            720 * (Apl : ℝ) * E := by
        calc
          _ ≤ 720 * (Apl : ℝ) * x *
              Real.log ((q : ℝ) * x) ^ 2 / T := hl
          _ = 720 * (Apl : ℝ) * E := by
            rw [hlogEq]
            dsimp [E, dirichletExplicitFormulaErrorScale]
            ring_nf
      exact ⟨hhUpper.trans (hscaleWithC Aph hAphA 640 (by norm_num)),
        hhLower.trans (hscaleWithC Aph hAphA 640 (by norm_num)),
        hlBound.trans (hscaleWithoutC Apl hAplA 720 (by norm_num))⟩
  have hremainder :=
    norm_dirichletExplicitFormulaShallowContourRemainder_le
      chi hCReal hE hedgeBounds.2.1 hedgeBounds.1 hedgeBounds.2.2
  have hshellBound :
      ‖dirichletNontrivialZeroKernelSum chi x U -
          dirichletNontrivialZeroKernelSum chi x T‖ ≤
        32 * (A : ℝ) * E := by
    exact hshellRaw.trans (hscaleWithoutC As hAsA 32 (by norm_num))
  have hmainDifference :
      ‖dirichletExplicitFormulaMainZeroTerms chi x U -
          dirichletExplicitFormulaMainZeroTerms chi x T‖ =
        ‖dirichletNontrivialZeroKernelSum chi x U -
          dirichletNontrivialZeroKernelSum chi x T‖ := by
    have heq :
        dirichletExplicitFormulaMainZeroTerms chi x U -
            dirichletExplicitFormulaMainZeroTerms chi x T =
          -(dirichletNontrivialZeroKernelSum chi x U -
            dirichletNontrivialZeroKernelSum chi x T) := by
      simp only [dirichletExplicitFormulaMainZeroTerms]
      ring_nf
    rw [heq, norm_neg]
  have hdecomp :
      dirichletExplicitFormulaNormalizedRightEdge chi x U -
          dirichletExplicitFormulaMainZeroTerms chi x T =
        dirichletExplicitFormulaShallowContourRemainder chi x U +
          dirichletExplicitFormulaShallowMainTermCorrection chi x +
          (dirichletExplicitFormulaMainZeroTerms chi x U -
            dirichletExplicitFormulaMainZeroTerms chi x T) := by
    rw [hcontour, hcandidates]
    ring_nf
  rw [hdecomp]
  calc
    _ ≤ ‖dirichletExplicitFormulaShallowContourRemainder chi x U‖ +
          ‖dirichletExplicitFormulaShallowMainTermCorrection chi x‖ +
          ‖dirichletExplicitFormulaMainZeroTerms chi x U -
            dirichletExplicitFormulaMainZeroTerms chi x T‖ := norm_add₃_le
    _ ≤ 1640 * (A : ℝ) * C * E + 4 * E + 32 * (A : ℝ) * E := by
      rw [hmainDifference]
      gcongr
    _ ≤ 1700 * (A : ℝ) * C * E := by
      have hAReal : (37 : ℝ) ≤ A := by exact_mod_cast hA
      have hANonneg : (0 : ℝ) ≤ A := by linarith
      have hAE : 0 ≤ (A : ℝ) * E := mul_nonneg hANonneg hE
      nlinarith [mul_nonneg (sub_nonneg.mpr hCReal) hAE,
        mul_nonneg (sub_nonneg.mpr hAReal) hE]
    _ = 1700 * (A : ℝ) * C *
        dirichletExplicitFormulaErrorScale x q T := by rfl

end PrimeGap186
