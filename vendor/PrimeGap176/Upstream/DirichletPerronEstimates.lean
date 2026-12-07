/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.DirichletContourShifts

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
open scoped Interval

noncomputable def dirichletPerronKernel
    (y alpha U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -U..U,
      (y : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I)

noncomputable def dirichletPerronNaturalWeight (x n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n < x then 1
  else if n = x then 1 / 2
  else 0

@[simp]
theorem dirichletPerronNaturalWeight_of_pos_of_lt
    {x n : ℕ} (hn : 0 < n) (hnx : n < x) :
    dirichletPerronNaturalWeight x n = 1 := by
  simp [dirichletPerronNaturalWeight, hn.ne', hnx]

@[simp]
theorem dirichletPerronNaturalWeight_self {x : ℕ} (hx : 0 < x) :
    dirichletPerronNaturalWeight x x = 1 / 2 := by
  simp [dirichletPerronNaturalWeight, hx.ne']

@[simp]
theorem dirichletPerronNaturalWeight_of_lt
    {x n : ℕ} (hxn : x < n) :
    dirichletPerronNaturalWeight x n = 0 := by
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt hxn).ne'
  simp [dirichletPerronNaturalWeight, hn,
    Nat.not_lt.mpr hxn.le, hxn.ne']

theorem integral_inv_perronLine
    {alpha U : ℝ} (halpha : 0 < alpha) :
    (∫ t in -U..U, (1 : ℂ) / ((alpha : ℂ) + t * I)) =
      ((2 * Real.arctan (U / alpha) : ℝ) : ℂ) := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [I_mul_integral_div_add_mul_I halpha.ne' 1]
  simp [neg_div, div_neg, Real.arctan_neg]
  ring

theorem arctan_le_self_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Real.arctan z ≤ z := by
  have h := intervalIntegral.integral_mono_on hz
    (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 0) (b := z))
    (show IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 z by
      exact intervalIntegrable_const)
    (fun t _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))
  simpa using h

theorem dirichletPerronKernel_one_eq_arctan
    {alpha U : ℝ} (halpha : 0 < alpha) :
    dirichletPerronKernel 1 alpha U =
      ((Real.arctan (U / alpha) / Real.pi : ℝ) : ℂ) := by
  rw [dirichletPerronKernel]
  have hfun :
      (∫ t in -U..U,
        ((1 : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)) =
        ∫ t in -U..U, (1 : ℂ) / ((alpha : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp
  rw [hfun, integral_inv_perronLine halpha]
  push_cast
  field_simp [Real.pi_ne_zero]

theorem norm_dirichletPerronKernel_one_sub_half_le
    {alpha U : ℝ} (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ)‖ ≤
      alpha / (Real.pi * U) := by
  rw [dirichletPerronKernel_one_eq_arctan halpha]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hratio : 0 < U / alpha := div_pos hU halpha
  have hnonpos :
      Real.arctan (U / alpha) / Real.pi - 1 / 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ Real.pi_pos]
    nlinarith [Real.arctan_lt_pi_div_two (U / alpha)]
  rw [abs_of_nonpos hnonpos]
  have hinv : (U / alpha)⁻¹ = alpha / U := by
    field_simp
  have hidentity :
      -(Real.arctan (U / alpha) / Real.pi - 1 / 2) =
        Real.arctan (alpha / U) / Real.pi := by
    rw [← hinv, Real.arctan_inv_of_pos hratio]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hidentity]
  calc
    Real.arctan (alpha / U) / Real.pi ≤
        (alpha / U) / Real.pi :=
      div_le_div_of_nonneg_right
        (arctan_le_self_of_nonneg (div_nonneg halpha.le hU.le))
        Real.pi_pos.le
    _ = alpha / (Real.pi * U) := by field_simp

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
open scoped Interval

theorem dirichletExplicitFormulaKernel_imaginary
    {y t : ℝ} (hy : 0 < y) :
    dirichletExplicitFormulaKernel y ((t : ℂ) * I) =
      ∫ u in (0 : ℝ)..Real.log y,
        Complex.exp (((t : ℂ) * I) * (u : ℂ)) := by
  by_cases ht : t = 0
  · subst t
    simp [dirichletExplicitFormulaKernel_zero]
  · have htI : (t : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) I_ne_zero
    rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy htI,
      integral_exp_mul_complex htI]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
    simp
    ring_nf

theorem integral_exp_imaginary_frequency
    (U u : ℝ) :
    (∫ t in -U..U,
      Complex.exp (((t : ℂ) * I) * (u : ℂ))) =
      ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
  by_cases hu : u = 0
  · subst u
    simp
    ring
  have hchange := intervalIntegral.integral_comp_mul_left
    (f := fun v : ℝ => Complex.exp ((v : ℂ) * I)) hu
    (a := -U) (b := U)
  have hpoint (t : ℝ) :
      Complex.exp (((t : ℂ) * I) * (u : ℂ)) =
        Complex.exp (((u * t : ℝ) : ℂ) * I) := by
    congr 1
    push_cast
    ring
  calc
    (∫ t in -U..U,
        Complex.exp (((t : ℂ) * I) * (u : ℂ))) =
        ∫ t in -U..U,
          Complex.exp (((u * t : ℝ) : ℂ) * I) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact hpoint t
    _ = (u : ℂ)⁻¹ *
        ∫ v in u * (-U)..u * U,
          Complex.exp ((v : ℂ) * I) := by
      simpa [smul_eq_mul] using hchange
    _ = (u : ℂ)⁻¹ *
        ∫ v in -(U * u)..(U * u),
          Complex.exp ((v : ℂ) * I) := by
      congr 2 <;> ring
    _ = (u : ℂ)⁻¹ *
        ((2 * (U * u) * Real.sinc (U * u) : ℝ) : ℂ) := by
      rw [integral_exp_mul_I_eq_sinc]
      congr 1
      push_cast
      ring
    _ = ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hu]

theorem integral_dirichletExplicitFormulaKernel_imaginary
    {y U : ℝ} (hy : 0 < y) (hU : 0 < U) :
    (∫ t in -U..U,
      dirichletExplicitFormulaKernel y ((t : ℂ) * I)) =
      ((2 : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) := by
  let L := Real.log y
  let F : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (((t : ℂ) * I) * (u : ℂ))
  have hcont : ContinuousOn F.uncurry
      (uIcc (-U) U ×ˢ uIcc 0 L) := by
    apply Continuous.continuousOn
    fun_prop
  have hIntegrable : IntegrableOn F.uncurry
      (uIoc (-U) U ×ˢ uIoc 0 L) :=
    (ContinuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc) hcont).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := F) hIntegrable
  calc
    (∫ t in -U..U,
        dirichletExplicitFormulaKernel y ((t : ℂ) * I)) =
        ∫ t in -U..U, ∫ u in (0 : ℝ)..L, F t u := by
      apply intervalIntegral.integral_congr
      intro t _
      simpa [F, L] using dirichletExplicitFormulaKernel_imaginary
        (y := y) (t := t) hy
    _ = ∫ u in (0 : ℝ)..L, ∫ t in -U..U, F t u := hswap
    _ = ∫ u in (0 : ℝ)..L,
        ((2 * U * Real.sinc (U * u) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u _
      exact integral_exp_imaginary_frequency U u
    _ = ((2 * U : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..L, (Real.sinc (U * u) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      push_cast
      ring
    _ = ((2 * U : ℝ) : ℂ) *
        ((U : ℂ)⁻¹ *
          ∫ u in (0 : ℝ)..(U * L), (Real.sinc u : ℂ)) := by
      rw [intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => (Real.sinc u : ℂ)) hU.ne']
      simp
    _ = ((2 : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) := by
      rw [← intervalIntegral.integral_ofReal]
      dsimp [L]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hU.ne']

theorem norm_dirichletExplicitFormulaKernel_horizontal_le_five_div
    {y r t U : ℝ} (hy : 0 < y) (hyUpper : y ≤ 2)
    (hr : 0 ≤ r) (hrUpper : r ≤ 2) (hU : 0 < U)
    (hUt : U ≤ |t|) :
    ‖dirichletExplicitFormulaKernel y ((r : ℂ) + t * I)‖ ≤ 5 / U := by
  have hs : (r : ℂ) + t * I ≠ 0 := by
    intro hs
    have him := congrArg Complex.im hs
    simp at him
    subst t
    simp at hUt
    linarith
  have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
    calc
      U ≤ |t| := hUt
      _ = |((r : ℂ) + t * I).im| := by simp
      _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
  have hpow :
      ‖(y : ℂ) ^ ((r : ℂ) + t * I)‖ ≤ 4 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    calc
      y ^ r ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow hy.le hyUpper hr
      _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hrUpper
      _ = 4 := by norm_num
  rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy hs,
    norm_div]
  have hdenPos : 0 < ‖(r : ℂ) + t * I‖ := hU.trans_le hden
  calc
    ‖(y : ℂ) ^ ((r : ℂ) + t * I) - 1‖ /
        ‖(r : ℂ) + t * I‖ ≤
        (‖(y : ℂ) ^ ((r : ℂ) + t * I)‖ + 1) /
          ‖(r : ℂ) + t * I‖ := by
      gcongr
      simpa using norm_sub_le
        ((y : ℂ) ^ ((r : ℂ) + t * I)) 1
    _ ≤ 5 / ‖(r : ℂ) + t * I‖ := by
      apply div_le_div_of_nonneg_right ?_ hdenPos.le
      linarith
    _ ≤ 5 / U := div_le_div_of_nonneg_left (by norm_num) hU hden

theorem norm_regularized_vertical_difference_le
    {y alpha U : ℝ} (hyLower : 1 / 2 ≤ y) (hyUpper : y ≤ 2)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖(∫ t in -U..U,
        dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) -
      ∫ t in -U..U,
        dirichletExplicitFormulaKernel y ((t : ℂ) * I)‖ ≤
      10 * alpha / U := by
  have hy : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hyLower
  let bottom : ℂ := ∫ r in (0 : ℝ)..alpha,
    dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)
  let top : ℂ := ∫ r in (0 : ℝ)..alpha,
    dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)
  let right : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)
  let left : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((t : ℂ) * I)
  have hboundary :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (dirichletExplicitFormulaKernel y)
      (Complex.mk 0 (-U)) (Complex.mk alpha U)
      (differentiable_dirichletExplicitFormulaKernel y).differentiableOn
  have hboundary' : bottom - top + I * right - I * left = 0 := by
    simpa [bottom, top, right, left, smul_eq_mul, mul_comm,
      sub_eq_add_neg] using hboundary
  have hsolve : I * (right - left) = top - bottom := by
    linear_combination hboundary'
  have hnorm : ‖right - left‖ ≤ ‖top‖ + ‖bottom‖ := by
    calc
      ‖right - left‖ = ‖I * (right - left)‖ := by simp
      _ = ‖top - bottom‖ := by rw [hsolve]
      _ ≤ ‖top‖ + ‖bottom‖ := norm_sub_le _ _
  have htop : ‖top‖ ≤ 5 * alpha / U := by
    dsimp [top]
    calc
      ‖∫ r in (0 : ℝ)..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)‖ ≤
          (5 / U) * |alpha - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (by
          intro r hr
          rw [uIoc_of_le halpha.le] at hr
          exact norm_dirichletExplicitFormulaKernel_horizontal_le_five_div
            hy hyUpper hr.1.le (hr.2.trans halphaUpper) hU (le_abs_self U))
      _ = 5 * alpha / U := by rw [sub_zero, abs_of_pos halpha]; ring
  have hbottom : ‖bottom‖ ≤ 5 * alpha / U := by
    dsimp [bottom]
    calc
      ‖∫ r in (0 : ℝ)..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)‖ ≤
          (5 / U) * |alpha - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (by
          intro r hr
          rw [uIoc_of_le halpha.le] at hr
          have hbound :=
            norm_dirichletExplicitFormulaKernel_horizontal_le_five_div
              (y := y) (r := r) (t := -U) hy hyUpper hr.1.le
                (hr.2.trans halphaUpper) hU
                  (by simpa only [abs_neg] using le_abs_self U)
          have heq : (r : ℂ) - U * I = (r : ℂ) + ((-U : ℝ) : ℂ) * I := by
            push_cast
            ring
          rw [heq]
          exact hbound)
      _ = 5 * alpha / U := by rw [sub_zero, abs_of_pos halpha]; ring
  change ‖right - left‖ ≤ 10 * alpha / U
  exact hnorm.trans <| calc
    ‖top‖ + ‖bottom‖ ≤
        5 * alpha / U + 5 * alpha / U := add_le_add htop hbottom
    _ = 10 * alpha / U := by ring

theorem dirichletPerronKernel_eq_regularized_add_endpoint
    {y alpha U : ℝ} (hy : 0 < y) (halpha : 0 < alpha) :
    dirichletPerronKernel y alpha U =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        (∫ t in -U..U,
          dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) +
      dirichletPerronKernel 1 alpha U := by
  let R : ℝ → ℂ := fun t =>
    dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)
  let P : ℝ → ℂ := fun t => (1 : ℂ) / ((alpha : ℂ) + t * I)
  have hR : Continuous R :=
    (differentiable_dirichletExplicitFormulaKernel y).continuous.comp
      (by fun_prop)
  have hP : Continuous P := by
    apply continuous_const.div₀
    · fun_prop
    · intro t ht
      exact halpha.ne' (by simpa using congrArg Complex.re ht)
  rw [dirichletPerronKernel, dirichletPerronKernel]
  have hpoint (t : ℝ) :
      (y : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I) = R t + P t := by
    have hs : (alpha : ℂ) + t * I ≠ 0 := by
      intro hs
      exact halpha.ne' (by simpa using congrArg Complex.re hs)
    dsimp [R, P]
    rw [dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy hs]
    field_simp
    ring
  have hone (t : ℝ) :
      ((1 : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I) = P t := by simp [P]
  rw [intervalIntegral.integral_congr (fun t _ => hpoint t),
    intervalIntegral.integral_add
      (hR.intervalIntegrable _ _) (hP.intervalIntegrable _ _),
    intervalIntegral.integral_congr (fun t _ => hone t)]
  ring

theorem norm_dirichletPerronKernel_sub_half_add_sinc_le
    {y alpha U : ℝ}
    (hyLower : 1 / 2 ≤ y) (hyUpper : y ≤ 2)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖dirichletPerronKernel y alpha U -
      (((1 / 2 +
        (∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u) /
          Real.pi : ℝ)) : ℂ)‖ ≤
      20 / (Real.pi * U) := by
  have hy : 0 < y := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hyLower
  let right : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)
  let left : ℂ := ∫ t in -U..U,
    dirichletExplicitFormulaKernel y ((t : ℂ) * I)
  let S : ℝ := ∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have hdiff : ‖right - left‖ ≤ 10 * alpha / U :=
    norm_regularized_vertical_difference_le
      hyLower hyUpper halpha halphaUpper hU
  have hleft : left = ((2 : ℝ) : ℂ) * (S : ℂ) :=
    integral_dirichletExplicitFormulaKernel_imaginary hy hU
  have hsplit :
      dirichletPerronKernel y alpha U =
        c * right + dirichletPerronKernel 1 alpha U :=
    dirichletPerronKernel_eq_regularized_add_endpoint hy halpha
  have hc : ‖c‖ = 1 / (2 * Real.pi) := by
    dsimp [c]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    norm_num
  have hsinc : c * left = ((S / Real.pi : ℝ) : ℂ) := by
    rw [hleft]
    dsimp [c]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hendpoint := norm_dirichletPerronKernel_one_sub_half_le halpha hU
  rw [hsplit]
  have hrewrite :
      c * right + dirichletPerronKernel 1 alpha U -
          (((1 / 2 + S / Real.pi : ℝ)) : ℂ) =
        c * (right - left) +
          (dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ)) := by
    rw [mul_sub, hsinc]
    push_cast
    ring
  change ‖c * right + dirichletPerronKernel 1 alpha U -
      (((1 / 2 + S / Real.pi : ℝ)) : ℂ)‖ ≤ _
  rw [hrewrite]
  calc
    ‖c * (right - left) +
        (dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ))‖ ≤
        ‖c‖ * ‖right - left‖ +
          ‖dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ)‖ := by
      simpa [norm_mul] using norm_add_le
        (c * (right - left))
        (dirichletPerronKernel 1 alpha U - (1 / 2 : ℂ))
    _ ≤ (1 / (2 * Real.pi)) * (10 * alpha / U) +
          alpha / (Real.pi * U) := add_le_add
      (mul_le_mul_of_nonneg_left hdiff (by positivity) |>.trans_eq (by rw [hc]))
      hendpoint
    _ ≤ 20 / (Real.pi * U) := by
      field_simp [Real.pi_ne_zero, hU.ne']
      nlinarith

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
open scoped Interval

theorem abs_half_add_sincIntegral_sub_step_le
    {A : ℝ} (hA : A ≠ 0) :
    |1 / 2 +
        (∫ u in (0 : ℝ)..A, Real.sinc u) / Real.pi -
          (if 0 < A then 1 else 0)| ≤
      min 1 (1 / |A|) := by
  let S : ℝ := ∫ u in (0 : ℝ)..A, Real.sinc u
  have hAabs : 0 < |A| := abs_pos.mpr hA
  by_cases hlarge : 1 ≤ |A|
  · rw [min_eq_right ((div_le_one hAabs).2 hlarge)]
    have htail :=
      abs_integral_sinc_sub_sign_pi_div_two_le_inv_abs hA
    by_cases hApos : 0 < A
    · rw [if_pos hApos, Real.sign_of_pos hApos] at *
      have htailS : |S - Real.pi / 2| ≤ |A| ^ (-1 : ℤ) := by
        simpa [S] using htail
      calc
        |1 / 2 + S / Real.pi - 1| =
            |S - Real.pi / 2| / Real.pi := by
          rw [show 1 / 2 + S / Real.pi - 1 =
              (S - Real.pi / 2) / Real.pi by
            field_simp [Real.pi_ne_zero]
            ring,
            abs_div, abs_of_pos Real.pi_pos]
        _ ≤ (|A| ^ (-1 : ℤ)) / Real.pi :=
          div_le_div_of_nonneg_right htailS Real.pi_pos.le
        _ ≤ 1 / |A| := by
          rw [zpow_neg_one]
          have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hinv : 0 ≤ |A|⁻¹ := inv_nonneg.mpr hAabs.le
          rw [one_div]
          exact (div_le_iff₀ Real.pi_pos).2
            (by simpa using mul_le_mul_of_nonneg_left hpi hinv)
    · have hAneg : A < 0 := lt_of_le_of_ne (le_of_not_gt hApos) hA
      rw [if_neg hApos, Real.sign_of_neg hAneg] at *
      have htailS : |S + Real.pi / 2| ≤ |A| ^ (-1 : ℤ) := by
        simpa [S] using htail
      calc
        |1 / 2 + S / Real.pi - 0| =
            |S + Real.pi / 2| / Real.pi := by
          rw [show 1 / 2 + S / Real.pi - 0 =
              (S + Real.pi / 2) / Real.pi by
            field_simp [Real.pi_ne_zero]
            ring,
            abs_div, abs_of_pos Real.pi_pos]
        _ ≤ (|A| ^ (-1 : ℤ)) / Real.pi :=
          div_le_div_of_nonneg_right htailS Real.pi_pos.le
        _ ≤ 1 / |A| := by
          rw [zpow_neg_one]
          have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hinv : 0 ≤ |A|⁻¹ := inv_nonneg.mpr hAabs.le
          rw [one_div]
          exact (div_le_iff₀ Real.pi_pos).2
            (by simpa using mul_le_mul_of_nonneg_left hpi hinv)
  · have hsmall : |A| ≤ 1 := le_of_not_ge hlarge
    rw [min_eq_left]
    · have hS : |S| ≤ |A| := by
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := A) (C := (1 : ℝ)) (f := Real.sinc)
          (fun u _ => by
            simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one u)
        simpa [S, Real.norm_eq_abs] using hbound
      have hInvPi : 1 / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]
      have hStep :
          |(1 / 2 : ℝ) - (if 0 < A then 1 else 0)| = 1 / 2 := by
        split_ifs <;> norm_num
      calc
        |1 / 2 + S / Real.pi - (if 0 < A then 1 else 0)| =
            |((1 / 2 : ℝ) - (if 0 < A then 1 else 0)) +
              S / Real.pi| := by congr 1; ring
        _ ≤ |(1 / 2 : ℝ) - (if 0 < A then 1 else 0)| +
            |S / Real.pi| := abs_add_le _ _
        _ = 1 / 2 + |S| / Real.pi := by
          rw [hStep, abs_div, abs_of_pos Real.pi_pos]
        _ ≤ 1 / 2 + 1 / Real.pi := by
          gcongr
          exact hS.trans hsmall
        _ ≤ 1 := by linarith
    · exact (one_le_div hAabs).2 hsmall

theorem one_div_abs_log_div_le
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyUpper : y < 2 * x) (hne : x ≠ y) :
    1 / |Real.log (x / y)| ≤ 2 * x / |x - y| := by
  by_cases hxy : x < y
  · have hratio : 0 < y / x := div_pos hy hx
    have hratioInv : (y / x)⁻¹ = x / y := by field_simp
    have hlower := Real.one_sub_inv_le_log_of_pos hratio
    rw [hratioInv] at hlower
    have hrewrite : 1 - x / y = (y - x) / y := by field_simp
    rw [hrewrite] at hlower
    have hlogInv : Real.log (y / x) = -Real.log (x / y) := by
      rw [show y / x = (x / y)⁻¹ by field_simp, Real.log_inv]
    rw [hlogInv] at hlower
    have hlogNeg : Real.log (x / y) < 0 :=
      Real.log_neg (div_pos hx hy) ((div_lt_one hy).2 hxy)
    have hdiff : 0 < y - x := sub_pos.mpr hxy
    rw [abs_of_neg hlogNeg, abs_of_neg (sub_neg.mpr hxy)]
    have hrecip :
        1 / (-Real.log (x / y)) ≤ y / (y - x) := by
      have hbase : 0 < (y - x) / y := div_pos hdiff hy
      calc
        1 / (-Real.log (x / y)) ≤ 1 / ((y - x) / y) :=
          one_div_le_one_div_of_le hbase hlower
        _ = y / (y - x) := by field_simp
    calc
      1 / -Real.log (x / y) ≤ y / (y - x) := hrecip
      _ ≤ 2 * x / (y - x) :=
        div_le_div_of_nonneg_right hyUpper.le hdiff.le
      _ = 2 * x / -(x - y) := by congr 1; ring
  · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hxy) hne.symm
    have hratio : 0 < x / y := div_pos hx hy
    have hlower := Real.one_sub_inv_le_log_of_pos hratio
    have hrewrite : 1 - (x / y)⁻¹ = (x - y) / x := by field_simp
    rw [hrewrite] at hlower
    have hlogPos : 0 < Real.log (x / y) :=
      Real.log_pos ((one_lt_div hy).2 hyx)
    have hdiff : 0 < x - y := sub_pos.mpr hyx
    rw [abs_of_pos hlogPos, abs_of_pos hdiff]
    calc
      1 / Real.log (x / y) ≤ 1 / ((x - y) / x) :=
        one_div_le_one_div_of_le (div_pos hdiff hx) hlower
      _ = x / (x - y) := by field_simp
      _ ≤ 2 * x / (x - y) := by
        exact div_le_div_of_nonneg_right (by linarith) hdiff.le

theorem min_log_error_le_distance_error
    {x y U : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyUpper : y < 2 * x) (hne : x ≠ y) (hU : 0 < U) :
    min 1 (1 / (U * |Real.log (x / y)|)) ≤
      min 1 (2 * x / (U * |x - y|)) := by
  apply min_le_min_left
  have hbase := one_div_abs_log_div_le hx hy hyUpper hne
  have hlog : Real.log (x / y) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (div_pos hx hy) (by
      intro hratio
      apply hne
      exact (div_eq_one_iff_eq hy.ne').mp hratio)
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
  calc
    1 / (U * |Real.log (x / y)|) =
        (1 / |Real.log (x / y)|) / U := by
      field_simp [hU.ne', hlog]
    _ ≤ (2 * x / |x - y|) / U :=
      div_le_div_of_nonneg_right hbase hU.le
    _ = 2 * x / (U * |x - y|) := by
      field_simp [hU.ne', hdiff]

theorem norm_dirichletPerronKernel_sub_naturalWeight_central_le
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hLower : (x : ℝ) / 2 < (n : ℝ))
    (hUpper : (n : ℝ) < 2 * x) (hne : n ≠ x)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖dirichletPerronKernel ((x : ℝ) / n) alpha U -
      (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
      min 1 (2 * (x : ℝ) /
        (U * |(x : ℝ) - n|)) + 20 / (Real.pi * U) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let y : ℝ := (x : ℝ) / n
  have hy : 0 < y := div_pos hxR hnR
  have hyLower : (1 / 2 : ℝ) ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hnR]
    nlinarith
  have hyUpper : y ≤ 2 := by
    dsimp [y]
    rw [div_le_iff₀ hnR]
    nlinarith
  have hxy : (x : ℝ) ≠ (n : ℝ) := by exact_mod_cast hne.symm
  have hyOne : y ≠ 1 := by
    intro hyOne
    apply hxy
    exact (div_eq_one_iff_eq hnR.ne').mp hyOne
  have hlog : Real.log y ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hy hyOne
  have hA : U * Real.log y ≠ 0 := mul_ne_zero hU.ne' hlog
  let S : ℝ := ∫ u in (0 : ℝ)..(U * Real.log y), Real.sinc u
  let approx : ℂ := ((1 / 2 + S / Real.pi : ℝ) : ℂ)
  have hcentral :
      ‖dirichletPerronKernel y alpha U - approx‖ ≤
        20 / (Real.pi * U) :=
    norm_dirichletPerronKernel_sub_half_add_sinc_le
      hyLower hyUpper halpha halphaUpper hU
  have hstepRaw := abs_half_add_sincIntegral_sub_step_le hA
  change |1 / 2 + S / Real.pi -
      (if 0 < U * Real.log y then 1 else 0)| ≤
    min 1 (1 / |U * Real.log y|) at hstepRaw
  have hweight :
      (if 0 < U * Real.log y then (1 : ℝ) else 0) =
        dirichletPerronNaturalWeight x n := by
    rcases lt_or_gt_of_ne hne with hnx | hxn
    · have hyOneLt : 1 < y := by
        dsimp [y]
        rw [lt_div_iff₀ hnR]
        have hnxR : (n : ℝ) < x := by exact_mod_cast hnx
        simpa using hnxR
      have hApos : 0 < U * Real.log y :=
        mul_pos hU (Real.log_pos hyOneLt)
      rw [if_pos hApos,
        dirichletPerronNaturalWeight_of_pos_of_lt hn hnx]
    · have hyLtOne : y < 1 := by
        dsimp [y]
        exact (div_lt_one hnR).2 (by exact_mod_cast hxn)
      have hAneg : U * Real.log y < 0 :=
        mul_neg_of_pos_of_neg hU (Real.log_neg hy hyLtOne)
      rw [if_neg hAneg.not_gt,
        dirichletPerronNaturalWeight_of_lt hxn]
  have hstep :
      ‖approx - (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
        min 1 (1 / (U * |Real.log y|)) := by
    rw [hweight, abs_mul, abs_of_pos hU] at hstepRaw
    dsimp [approx]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hstepRaw
  have hdistance :
      min 1 (1 / (U * |Real.log y|)) ≤
        min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) := by
    dsimp [y]
    exact min_log_error_le_distance_error hxR hnR hUpper hxy hU
  change ‖dirichletPerronKernel y alpha U -
    (dirichletPerronNaturalWeight x n : ℂ)‖ ≤ _
  calc
    ‖dirichletPerronKernel y alpha U -
        (dirichletPerronNaturalWeight x n : ℂ)‖ =
        ‖(dirichletPerronKernel y alpha U - approx) +
          (approx - (dirichletPerronNaturalWeight x n : ℂ))‖ := by
      congr 1
      ring
    _ ≤ ‖dirichletPerronKernel y alpha U - approx‖ +
        ‖approx - (dirichletPerronNaturalWeight x n : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ 20 / (Real.pi * U) +
        min 1 (1 / (U * |Real.log y|)) := add_le_add hcentral hstep
    _ ≤ 20 / (Real.pi * U) +
        min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
      add_le_add_right hdistance _
    _ = min 1 (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) +
        20 / (Real.pi * U) := add_comm _ _

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
open scoped Interval

noncomputable def dirichletPerronQuotient
    (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ s / s

theorem differentiableOn_dirichletPerronQuotient_positiveRectangle
    {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
    (halphaR : alpha ≤ R) :
    DifferentiableOn ℂ (dirichletPerronQuotient y)
      ([[alpha, R]] ×ℂ [[-U, U]]) := by
  apply DifferentiableOn.fun_div
  · exact (differentiable_id.const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).differentiableOn
  · exact differentiableOn_id
  · intro s hs
    rw [Complex.mem_reProdIm, uIcc_of_le halphaR] at hs
    intro hsZero
    have hre := congrArg Complex.re hsZero
    simp at hre
    linarith [hs.1.1]

theorem norm_dirichletPerronQuotient_horizontal_le
    {y alpha R U t : ℝ} (hy : 0 < y) (hyOne : y < 1)
    (halphaR : alpha ≤ R) (hU : 0 < U) (hUt : U ≤ |t|) :
    ‖∫ r in alpha..R,
      dirichletPerronQuotient y ((r : ℂ) + t * I)‖ ≤
      y ^ alpha / (U * (-Real.log y)) := by
  have hlog : Real.log y < 0 := Real.log_neg hy hyOne
  let g : ℝ → ℝ := fun r => y ^ r / U
  have hg : Continuous g :=
    (Real.continuous_const_rpow hy.ne').div_const U
  have hpoint (r : ℝ) :
      ‖dirichletPerronQuotient y ((r : ℂ) + t * I)‖ ≤ g r := by
    rw [dirichletPerronQuotient, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
      calc
        U ≤ |t| := hUt
        _ = |((r : ℂ) + t * I).im| := by simp
        _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le r) hU hden
  have hderiv (r : ℝ) :
      HasDerivAt (fun u : ℝ => y ^ u / (U * Real.log y)) (g r) r := by
    have hraw := (Real.hasStrictDerivAt_const_rpow hy r).hasDerivAt
      |>.div_const (U * Real.log y)
    have hcoeff :
        y ^ r * Real.log y / (U * Real.log y) = y ^ r / U := by
      field_simp [hU.ne', hlog.ne]
    simpa [g, hcoeff] using hraw
  have hgInt : IntervalIntegrable g volume alpha R :=
    hg.intervalIntegrable _ _
  calc
    ‖∫ r in alpha..R,
        dirichletPerronQuotient y ((r : ℂ) + t * I)‖ ≤
        ∫ r in alpha..R, g r :=
      intervalIntegral.norm_integral_le_of_norm_le halphaR
        (Eventually.of_forall fun r _ => hpoint r) hgInt
    _ = y ^ R / (U * Real.log y) -
        y ^ alpha / (U * Real.log y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hderiv r) hgInt
    _ = (y ^ alpha - y ^ R) / (U * (-Real.log y)) := by ring
    _ ≤ y ^ alpha / (U * (-Real.log y)) := by
      have hden : 0 < U * (-Real.log y) := mul_pos hU (neg_pos.mpr hlog)
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg hy.le R]) hden.le

theorem norm_dirichletPerronQuotient_farVertical_le
    {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
    (halphaR : alpha ≤ R) :
    ‖∫ t in -U..U,
      dirichletPerronQuotient y ((R : ℂ) + t * I)‖ ≤
      (y ^ R / alpha) * (2 * |U|) := by
  change ‖∫ t in -U..U,
      (y : ℂ) ^ ((R : ℂ) + t * I) / ((R : ℂ) + t * I)‖ ≤
    (y ^ R / alpha) * (2 * |U|)
  calc
    ‖∫ t in -U..U,
        (y : ℂ) ^ ((R : ℂ) + t * I) / ((R : ℂ) + t * I)‖ ≤
        (y ^ R / alpha) * |U - (-U)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -U) (b := U) (C := y ^ R / alpha) (by
        intro t _
        change ‖(y : ℂ) ^ ((R : ℂ) + t * I) /
          ((R : ℂ) + t * I)‖ ≤ y ^ R / alpha
        rw [norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos hy]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        have hden : alpha ≤ ‖(R : ℂ) + t * I‖ := by
          calc
            alpha ≤ R := halphaR
            _ = |((R : ℂ) + t * I).re| := by
              simp [abs_of_nonneg (halpha.le.trans halphaR)]
            _ ≤ ‖(R : ℂ) + t * I‖ := Complex.abs_re_le_norm _
        exact div_le_div_of_nonneg_left
          (Real.rpow_nonneg hy.le R) halpha hden)
    _ = (y ^ R / alpha) * (2 * |U|) := by
      rw [show |U - (-U)| = 2 * |U| by
        rw [show U - (-U) = 2 * U by ring, abs_mul]
        norm_num]

theorem norm_dirichletPerronQuotient_vertical_le
    {y alpha U : ℝ} (hy : 0 < y) (hyOne : y < 1)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖∫ t in -U..U,
      dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
      2 * (y ^ alpha / (U * (-Real.log y))) := by
  let H : ℝ := y ^ alpha / (U * (-Real.log y))
  have hfinite (R : ℝ) (halphaR : alpha ≤ R) :
      ‖∫ t in -U..U,
        dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
        2 * H + (y ^ R / alpha) * (2 * U) := by
    let bottom : ℂ := ∫ r in alpha..R,
      dirichletPerronQuotient y ((r : ℂ) - U * I)
    let top : ℂ := ∫ r in alpha..R,
      dirichletPerronQuotient y ((r : ℂ) + U * I)
    let right : ℂ := ∫ t in -U..U,
      dirichletPerronQuotient y ((R : ℂ) + t * I)
    let left : ℂ := ∫ t in -U..U,
      dirichletPerronQuotient y ((alpha : ℂ) + t * I)
    have hboundary :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (dirichletPerronQuotient y)
        (Complex.mk alpha (-U)) (Complex.mk R U)
        (differentiableOn_dirichletPerronQuotient_positiveRectangle
          hy halpha halphaR)
    have hboundary' : bottom - top + I * right - I * left = 0 := by
      simpa [bottom, top, right, left, smul_eq_mul, mul_comm,
        sub_eq_add_neg] using hboundary
    have hsolve : I * left = bottom - top + I * right := by
      linear_combination -hboundary'
    have hnorm : ‖left‖ ≤ ‖bottom‖ + ‖top‖ + ‖right‖ := by
      calc
        ‖left‖ = ‖I * left‖ := by simp
        _ = ‖bottom - top + I * right‖ := by rw [hsolve]
        _ ≤ ‖bottom - top‖ + ‖I * right‖ := norm_add_le _ _
        _ ≤ (‖bottom‖ + ‖top‖) + ‖right‖ := by
          gcongr
          · exact norm_sub_le _ _
          · simp
    have hbottom : ‖bottom‖ ≤ H := by
      dsimp [bottom, H]
      have hbound := norm_dirichletPerronQuotient_horizontal_le
        (y := y) (alpha := alpha) (R := R) (U := U) (t := -U)
        hy hyOne halphaR hU (by simp [abs_of_pos hU])
      convert hbound using 1
      · apply congrArg norm
        apply intervalIntegral.integral_congr
        intro r _
        apply congrArg (dirichletPerronQuotient y)
        push_cast
        ring
    have htop : ‖top‖ ≤ H :=
      norm_dirichletPerronQuotient_horizontal_le
        hy hyOne halphaR hU (le_abs_self U)
    have hright : ‖right‖ ≤ (y ^ R / alpha) * (2 * U) := by
      simpa [abs_of_pos hU] using
        norm_dirichletPerronQuotient_farVertical_le
          (U := U) hy halpha halphaR
    change ‖left‖ ≤ 2 * H + (y ^ R / alpha) * (2 * U)
    exact hnorm.trans <| calc
      ‖bottom‖ + ‖top‖ + ‖right‖ ≤
          H + H + (y ^ R / alpha) * (2 * U) :=
        add_le_add (add_le_add hbottom htop) hright
      _ = 2 * H + (y ^ R / alpha) * (2 * U) := by ring
  have hyLimit : Tendsto (fun R : ℝ => y ^ R) atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one y (by linarith) hyOne
  have hlimit : Tendsto
      (fun R : ℝ => 2 * H + (y ^ R / alpha) * (2 * U))
      atTop (nhds (2 * H)) := by
    simpa using tendsto_const_nhds.add
      ((hyLimit.div_const alpha).mul_const (2 * U))
  exact ge_of_tendsto hlimit <|
    (eventually_ge_atTop alpha).mono fun R hR => hfinite R hR

theorem one_lt_pi_mul_log_two :
    (1 : ℝ) < Real.pi * Real.log 2 := by
  have hmul :
      (3 : ℝ) * 0.6931471803 < Real.pi * Real.log 2 :=
    mul_lt_mul Real.pi_gt_three Real.log_two_gt_d9.le
      (by norm_num) Real.pi_pos.le
  exact (by norm_num : (1 : ℝ) < 3 * 0.6931471803).trans hmul

theorem norm_dirichletPerronKernel_lowBase_le
    {y alpha U : ℝ} (hy : 0 < y) (hyUpper : y ≤ 1 / 2)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel y alpha U‖ ≤ y ^ alpha / U := by
  have hyOne : y < 1 := hyUpper.trans_lt (by norm_num)
  have hlog : Real.log y < 0 := Real.log_neg hy hyOne
  have hraw := norm_dirichletPerronQuotient_vertical_le
    hy hyOne halpha hU
  rw [dirichletPerronKernel, norm_mul]
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹)‖ *
      ‖∫ t in -U..U,
        dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
    y ^ alpha / U
  rw [norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  have hsharp :
      (1 / (2 * Real.pi)) *
        ‖∫ t in -U..U,
          dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
        y ^ alpha / (Real.pi * U * (-Real.log y)) := by
    calc
      (1 / (2 * Real.pi)) *
          ‖∫ t in -U..U,
            dirichletPerronQuotient y ((alpha : ℂ) + t * I)‖ ≤
          (1 / (2 * Real.pi)) *
            (2 * (y ^ alpha / (U * (-Real.log y)))) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = y ^ alpha / (Real.pi * U * (-Real.log y)) := by
        field_simp [Real.pi_ne_zero, hU.ne', hlog.ne]
  have hfactor : (2 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := by
    simp [div_eq_mul_inv]
  rw [hfactor]
  apply hsharp.trans
  have hlogHalf : Real.log y ≤ -Real.log 2 := by
    calc
      Real.log y ≤ Real.log (1 / 2 : ℝ) :=
        Real.log_le_log hy hyUpper
      _ = -Real.log 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          Real.log_inv]
  have hden : U ≤ Real.pi * U * (-Real.log y) := by
    calc
      U = U * 1 := by ring
      _ ≤ U * (Real.pi * Real.log 2) :=
        mul_le_mul_of_nonneg_left one_lt_pi_mul_log_two.le hU.le
      _ ≤ U * (Real.pi * (-Real.log y)) := by
        gcongr
        linarith
      _ = Real.pi * U * (-Real.log y) := by ring
  exact div_le_div_of_nonneg_left
    (Real.rpow_nonneg hy.le alpha) hU hden

noncomputable def dirichletPerronHighQuotient
    (y : ℝ) (s : ℂ) : ℂ :=
  (y : ℂ) ^ s / s

theorem dirichletPerronHighQuotient_eq_kernel_add_inv
    {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) :
    dirichletPerronHighQuotient y s =
      dirichletExplicitFormulaKernel y s + 1 / s := by
  rw [dirichletPerronHighQuotient,
    dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hy hs]
  field_simp
  ring

theorem integral_dirichletPerronHighQuotient_eq_kernel_add_inv
    {y a b : ℝ} (hy : 0 < y) (g : ℝ → ℂ)
    (hg : Continuous g) (hgZero : ∀ t, g t ≠ 0) :
    (∫ t in a..b, dirichletPerronHighQuotient y (g t)) =
      (∫ t in a..b, dirichletExplicitFormulaKernel y (g t)) +
        ∫ t in a..b, 1 / g t := by
  have hkernel : Continuous fun t : ℝ =>
      dirichletExplicitFormulaKernel y (g t) :=
    (differentiable_dirichletExplicitFormulaKernel y).continuous.comp hg
  have hinv : Continuous fun t : ℝ => (1 : ℂ) / g t := by
    apply continuous_const.div₀ hg
    intro t ht
    exact (hgZero t ht).elim
  rw [intervalIntegral.integral_congr (fun t _ =>
      dirichletPerronHighQuotient_eq_kernel_add_inv hy (hgZero t)),
    intervalIntegral.integral_add
      (hkernel.intervalIntegrable _ _) (hinv.intervalIntegrable _ _)]

theorem norm_dirichletPerronHighQuotient_horizontal_le
    {y alpha R U t : ℝ} (hy : 0 < y) (hyOne : 1 < y)
    (horder : -R ≤ alpha) (hU : 0 < U) (hUt : U ≤ |t|) :
    ‖∫ r in -R..alpha,
      dirichletPerronHighQuotient y ((r : ℂ) + t * I)‖ ≤
      y ^ alpha / (U * Real.log y) := by
  have hlog : 0 < Real.log y := Real.log_pos hyOne
  let g : ℝ → ℝ := fun r => y ^ r / U
  have hg : Continuous g :=
    (Real.continuous_const_rpow hy.ne').div_const U
  have hpoint (r : ℝ) :
      ‖dirichletPerronHighQuotient y ((r : ℂ) + t * I)‖ ≤ g r := by
    rw [dirichletPerronHighQuotient, norm_div,
      Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hden : U ≤ ‖(r : ℂ) + t * I‖ := by
      calc
        U ≤ |t| := hUt
        _ = |((r : ℂ) + t * I).im| := by simp
        _ ≤ ‖(r : ℂ) + t * I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left
      (Real.rpow_nonneg hy.le r) hU hden
  have hderiv (r : ℝ) :
      HasDerivAt (fun u : ℝ => y ^ u / (U * Real.log y)) (g r) r := by
    have hraw := (Real.hasStrictDerivAt_const_rpow hy r).hasDerivAt
      |>.div_const (U * Real.log y)
    have hcoeff :
        y ^ r * Real.log y / (U * Real.log y) = y ^ r / U := by
      field_simp [hU.ne', hlog.ne']
    simpa [g, hcoeff] using hraw
  have hgInt : IntervalIntegrable g volume (-R) alpha :=
    hg.intervalIntegrable _ _
  calc
    ‖∫ r in -R..alpha,
        dirichletPerronHighQuotient y ((r : ℂ) + t * I)‖ ≤
        ∫ r in -R..alpha, g r :=
      intervalIntegral.norm_integral_le_of_norm_le horder
        (Eventually.of_forall fun r _ => hpoint r) hgInt
    _ = y ^ alpha / (U * Real.log y) -
        y ^ (-R) / (U * Real.log y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hderiv r) hgInt
    _ ≤ y ^ alpha / (U * Real.log y) := by
      have hden : 0 < U * Real.log y := mul_pos hU hlog
      exact sub_le_self _ (div_nonneg
        (Real.rpow_nonneg hy.le (-R)) hden.le)

theorem norm_dirichletPerronHighQuotient_farVertical_le
    {y alpha R U : ℝ} (hy : 0 < y) (halpha : 0 < alpha)
    (halphaR : alpha ≤ R) :
    ‖∫ t in -U..U,
      dirichletPerronHighQuotient y (((-R : ℝ) : ℂ) + t * I)‖ ≤
      (y ^ (-R) / alpha) * (2 * |U|) := by
  change ‖∫ t in -U..U,
      (y : ℂ) ^ (((-R : ℝ) : ℂ) + t * I) /
        (((-R : ℝ) : ℂ) + t * I)‖ ≤
    (y ^ (-R) / alpha) * (2 * |U|)
  calc
    ‖∫ t in -U..U,
        (y : ℂ) ^ (((-R : ℝ) : ℂ) + t * I) /
          (((-R : ℝ) : ℂ) + t * I)‖ ≤
        (y ^ (-R) / alpha) * |U - (-U)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -U) (b := U) (C := y ^ (-R) / alpha) (by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        have hden : alpha ≤ ‖(((-R : ℝ) : ℂ) + t * I)‖ := by
          calc
            alpha ≤ R := halphaR
            _ = |(((-R : ℝ) : ℂ) + t * I).re| := by
              simp [abs_of_nonneg (halpha.le.trans halphaR)]
            _ ≤ ‖(((-R : ℝ) : ℂ) + t * I)‖ := Complex.abs_re_le_norm _
        exact div_le_div_of_nonneg_left
          (Real.rpow_nonneg hy.le (-R)) halpha hden)
    _ = (y ^ (-R) / alpha) * (2 * |U|) := by
      rw [show |U - (-U)| = 2 * |U| by
        rw [show U - (-U) = 2 * U by ring, abs_mul]
        norm_num]

theorem norm_dirichletPerronHighQuotient_vertical_sub_residue_le
    {y alpha U : ℝ} (hy : 0 < y) (hyOne : 1 < y)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖(∫ t in -U..U,
        dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
      ((2 * Real.pi : ℝ) : ℂ)‖ ≤
      2 * (y ^ alpha / (U * Real.log y)) := by
  let H : ℝ := y ^ alpha / (U * Real.log y)
  have hfinite (R : ℝ) (halphaR : alpha ≤ R) :
      ‖(∫ t in -U..U,
          dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
        ((2 * Real.pi : ℝ) : ℂ)‖ ≤
        2 * H + (y ^ (-R) / alpha) * (2 * U) := by
    let bottom : ℂ := ∫ r in -R..alpha,
      dirichletPerronHighQuotient y ((r : ℂ) - U * I)
    let top : ℂ := ∫ r in -R..alpha,
      dirichletPerronHighQuotient y ((r : ℂ) + U * I)
    let right : ℂ := ∫ t in -U..U,
      dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)
    let left : ℂ := ∫ t in -U..U,
      dirichletPerronHighQuotient y (((-R : ℝ) : ℂ) + t * I)
    have hRpos : 0 < R := halpha.trans_le halphaR
    have hbottomSplit : bottom =
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)) +
        ∫ r in -R..alpha, 1 / ((r : ℂ) - U * I) := by
      dsimp [bottom]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun r : ℝ => (r : ℂ) - U * I) (by fun_prop) (fun r hr => by
          exact hU.ne' (by simpa using congrArg Complex.im hr))
    have htopSplit : top =
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)) +
        ∫ r in -R..alpha, 1 / ((r : ℂ) + U * I) := by
      dsimp [top]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun r : ℝ => (r : ℂ) + U * I) (by fun_prop) (fun r hr => by
          exact hU.ne' (by simpa using congrArg Complex.im hr))
    have hrightSplit : right =
        (∫ t in -U..U,
          dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) +
        ∫ t in -U..U, 1 / ((alpha : ℂ) + t * I) := by
      dsimp [right]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun t : ℝ => (alpha : ℂ) + t * I) (by fun_prop) (fun t ht => by
          exact halpha.ne' (by simpa using congrArg Complex.re ht))
    have hleftSplit : left =
        (∫ t in -U..U,
          dirichletExplicitFormulaKernel y (((-R : ℝ) : ℂ) + t * I)) +
        ∫ t in -U..U, 1 / (((-R : ℝ) : ℂ) + t * I) := by
      dsimp [left]
      exact integral_dirichletPerronHighQuotient_eq_kernel_add_inv hy
        (fun t : ℝ => (((-R : ℝ) : ℂ) + t * I)) (by fun_prop)
          (fun t ht => by
            exact hRpos.ne' (by simpa using congrArg Complex.re ht))
    have hregularized :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (dirichletExplicitFormulaKernel y)
        (Complex.mk (-R) (-U)) (Complex.mk alpha U)
        (differentiable_dirichletExplicitFormulaKernel y).differentiableOn
    have hregularized' :
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) - U * I)) -
        (∫ r in -R..alpha,
          dirichletExplicitFormulaKernel y ((r : ℂ) + U * I)) +
        I * (∫ t in -U..U,
          dirichletExplicitFormulaKernel y ((alpha : ℂ) + t * I)) -
        I * (∫ t in -U..U,
          dirichletExplicitFormulaKernel y (((-R : ℝ) : ℂ) + t * I)) = 0 := by
      simpa [smul_eq_mul, sub_eq_add_neg] using hregularized
    have hpoleWedge :=
      wedgeIntegral_add_wedgeIntegral_div_sub_eq_two_pi_I_mul
        (Complex.mk (-R) (-U)) (Complex.mk alpha U) 0 1
        (by simp; linarith) (by simpa using halpha)
        (by simpa using hU) (by simpa using hU)
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hpoleWedge
    have hpole :
        (∫ r in -R..alpha, 1 / ((r : ℂ) - U * I)) -
        (∫ r in -R..alpha, 1 / ((r : ℂ) + U * I)) +
        I * (∫ t in -U..U, 1 / ((alpha : ℂ) + t * I)) -
        I * (∫ t in -U..U, 1 / (((-R : ℝ) : ℂ) + t * I)) =
          2 * Real.pi * I := by
      simpa [smul_eq_mul, sub_eq_add_neg] using hpoleWedge
    have hboundary :
        bottom - top + I * right - I * left = 2 * Real.pi * I := by
      rw [hbottomSplit, htopSplit, hrightSplit, hleftSplit]
      linear_combination hregularized' + hpole
    have hsolve :
        I * (right - ((2 * Real.pi : ℝ) : ℂ)) =
          top - bottom + I * left := by
      calc
        I * (right - ((2 * Real.pi : ℝ) : ℂ)) =
            I * right - 2 * Real.pi * I := by
          push_cast
          ring
        _ = top - bottom + I * left := by
          linear_combination hboundary
    have hnorm :
        ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ ≤
          ‖top‖ + ‖bottom‖ + ‖left‖ := by
      calc
        ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ =
            ‖I * (right - ((2 * Real.pi : ℝ) : ℂ))‖ := by simp
        _ = ‖top - bottom + I * left‖ := by rw [hsolve]
        _ ≤ ‖top - bottom‖ + ‖I * left‖ := norm_add_le _ _
        _ ≤ (‖top‖ + ‖bottom‖) + ‖left‖ := by
          gcongr
          · exact norm_sub_le _ _
          · simp
    have horder : -R ≤ alpha := by linarith
    have hbottom : ‖bottom‖ ≤ H := by
      dsimp [bottom, H]
      have hbound := norm_dirichletPerronHighQuotient_horizontal_le
        (y := y) (alpha := alpha) (R := R) (U := U) (t := -U)
        hy hyOne horder hU (by simp [abs_of_pos hU])
      convert hbound using 1
      apply congrArg norm
      apply intervalIntegral.integral_congr
      intro r _
      apply congrArg (dirichletPerronHighQuotient y)
      push_cast
      ring
    have htop : ‖top‖ ≤ H :=
      norm_dirichletPerronHighQuotient_horizontal_le
        hy hyOne horder hU (le_abs_self U)
    have hleft : ‖left‖ ≤ (y ^ (-R) / alpha) * (2 * U) := by
      simpa [left, abs_of_pos hU] using
        norm_dirichletPerronHighQuotient_farVertical_le
          (U := U) hy halpha halphaR
    change ‖right - ((2 * Real.pi : ℝ) : ℂ)‖ ≤
      2 * H + (y ^ (-R) / alpha) * (2 * U)
    exact hnorm.trans <| calc
      ‖top‖ + ‖bottom‖ + ‖left‖ ≤
          H + H + (y ^ (-R) / alpha) * (2 * U) :=
        add_le_add (add_le_add htop hbottom) hleft
      _ = 2 * H + (y ^ (-R) / alpha) * (2 * U) := by ring
  have hyLimit : Tendsto (fun R : ℝ => y ^ (-R)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_atBot_of_base_gt_one y hyOne).comp
        tendsto_neg_atTop_atBot
  have hlimit : Tendsto
      (fun R : ℝ => 2 * H + (y ^ (-R) / alpha) * (2 * U))
      atTop (nhds (2 * H)) := by
    simpa using tendsto_const_nhds.add
      ((hyLimit.div_const alpha).mul_const (2 * U))
  exact ge_of_tendsto hlimit <|
    (eventually_ge_atTop alpha).mono fun R hR => hfinite R hR

theorem norm_dirichletPerronKernel_sub_one_highBase_le
    {y alpha U : ℝ} (hyLower : 2 ≤ y)
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel y alpha U - 1‖ ≤ y ^ alpha / U := by
  have hy : 0 < y := (by norm_num : (0 : ℝ) < 2).trans_le hyLower
  have hyOne : 1 < y := (by norm_num : (1 : ℝ) < 2).trans_le hyLower
  have hlog : 0 < Real.log y := Real.log_pos hyOne
  have hraw := norm_dirichletPerronHighQuotient_vertical_sub_residue_le
    hy hyOne halpha hU
  rw [dirichletPerronKernel]
  change ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) *
      (∫ t in -U..U,
        dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) - 1‖ ≤
    y ^ alpha / U
  have hscale :
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hnormalize :
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (∫ t in -U..U,
            dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) - 1 =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          ((∫ t in -U..U,
            dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
              ((2 * Real.pi : ℝ) : ℂ)) := by
    rw [mul_sub, hscale]
  rw [hnormalize, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  have hsharp :
      (1 / (2 * Real.pi)) *
          ‖(∫ t in -U..U,
              dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
            ((2 * Real.pi : ℝ) : ℂ)‖ ≤
        y ^ alpha / (Real.pi * U * Real.log y) := by
    calc
      (1 / (2 * Real.pi)) *
          ‖(∫ t in -U..U,
              dirichletPerronHighQuotient y ((alpha : ℂ) + t * I)) -
            ((2 * Real.pi : ℝ) : ℂ)‖ ≤
          (1 / (2 * Real.pi)) *
            (2 * (y ^ alpha / (U * Real.log y))) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = y ^ alpha / (Real.pi * U * Real.log y) := by
        field_simp [Real.pi_ne_zero, hU.ne', hlog.ne']
  have hfactor : (2 * Real.pi)⁻¹ = 1 / (2 * Real.pi) := by
    simp [div_eq_mul_inv]
  rw [hfactor]
  apply hsharp.trans
  have hlogTwo : Real.log 2 ≤ Real.log y :=
    Real.log_le_log (by norm_num) hyLower
  have hpiLogTwo : (1 : ℝ) ≤ Real.pi * Real.log 2 := by
    have hmul :
        (3 : ℝ) * 0.6931471803 < Real.pi * Real.log 2 :=
      mul_lt_mul Real.pi_gt_three Real.log_two_gt_d9.le
        (by norm_num) Real.pi_pos.le
    exact ((by norm_num : (1 : ℝ) < 3 * 0.6931471803).trans hmul).le
  have hden : U ≤ Real.pi * U * Real.log y := by
    calc
      U = U * 1 := by ring
      _ ≤ U * (Real.pi * Real.log 2) :=
        mul_le_mul_of_nonneg_left hpiLogTwo hU.le
      _ ≤ U * (Real.pi * Real.log y) := by gcongr
      _ = Real.pi * U * Real.log y := by ring
  exact div_le_div_of_nonneg_left
    (Real.rpow_nonneg hy.le alpha) hU hden

theorem norm_dirichletPerronKernel_sub_naturalWeight_outer_le
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hOuter : (n : ℝ) ≤ (x : ℝ) / 2 ∨
      2 * x ≤ (n : ℝ))
    (halpha : 0 < alpha) (hU : 0 < U) :
    ‖dirichletPerronKernel ((x : ℝ) / n) alpha U -
      (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
      (((x : ℝ) / n) ^ alpha) / U := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hx
  rcases hOuter with hLower | hUpper
  · have hnx : n < x := by
      exact_mod_cast (show (n : ℝ) < x by linarith)
    have hyLower : (2 : ℝ) ≤ (x : ℝ) / n := by
      rw [le_div_iff₀ hnReal]
      linarith
    rw [dirichletPerronNaturalWeight_of_pos_of_lt hn hnx]
    simpa using norm_dirichletPerronKernel_sub_one_highBase_le
      hyLower halpha hU
  · have hxn : x < n := by
      exact_mod_cast (show (x : ℝ) < n by linarith)
    have hy : (0 : ℝ) < (x : ℝ) / n := div_pos hxReal hnReal
    have hyUpper : (x : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hnReal]
      linarith
    rw [dirichletPerronNaturalWeight_of_lt hxn]
    simpa using norm_dirichletPerronKernel_lowBase_le
      hy hyUpper halpha hU

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

noncomputable def dirichletPerronNearError
    (x : ℕ) (U : ℝ) (n : ℕ) : ℝ :=
  if 0 < n ∧ (x : ℝ) / 2 < (n : ℝ) ∧
      (n : ℝ) < 2 * x ∧ n ≠ x then
    min 1 (2 * (x : ℝ) /
      (U * |(x : ℝ) - n|))
  else 0

theorem quarter_le_div_rpow
    {x n : ℕ} {alpha : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hUpper : (n : ℝ) < 2 * x)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2) :
    (1 / 4 : ℝ) ≤ ((x : ℝ) / n) ^ alpha := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let y : ℝ := (x : ℝ) / n
  have hy : 0 < y := div_pos hxR hnR
  have hyLower : (1 / 2 : ℝ) ≤ y := by
    dsimp [y]
    rw [le_div_iff₀ hnR]
    nlinarith
  by_cases hyOne : y ≤ 1
  · have hsquare : (1 / 4 : ℝ) ≤ y ^ (2 : ℕ) := by
      nlinarith
    have hsquareReal : (1 / 4 : ℝ) ≤ y ^ (2 : ℝ) := by
      simpa [Real.rpow_two] using hsquare
    have hpower : y ^ (2 : ℝ) ≤ y ^ alpha :=
      Real.rpow_le_rpow_of_exponent_ge hy hyOne halphaUpper
    simpa [y] using hsquareReal.trans hpower
  · have hone : (1 : ℝ) ≤ y := le_of_not_ge hyOne
    have hpower : (1 : ℝ) ≤ y ^ alpha :=
      Real.one_le_rpow hone halpha.le
    dsimp [y] at hpower ⊢
    linarith

theorem central_constant_le_ratio_power
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (hUpper : (n : ℝ) < 2 * x)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    20 / (Real.pi * U) ≤
      32 * (((x : ℝ) / n) ^ alpha) / U := by
  have hquarter := quarter_le_div_rpow hx hn hUpper
    halpha halphaUpper
  have hpi : 20 / Real.pi ≤ (8 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hpow :
      20 / Real.pi ≤ 32 * (((x : ℝ) / n) ^ alpha) := by
    nlinarith
  calc
    20 / (Real.pi * U) = (20 / Real.pi) / U := by ring
    _ ≤ (32 * (((x : ℝ) / n) ^ alpha)) / U :=
      div_le_div_of_nonneg_right hpow hU.le

theorem endpoint_constant_le
    {alpha U : ℝ} (halphaUpper : alpha ≤ 2) (hU : 0 < U) :
    alpha / (Real.pi * U) ≤ 32 / U := by
  have hpi : alpha / Real.pi ≤ (32 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  calc
    alpha / (Real.pi * U) = (alpha / Real.pi) / U := by ring
    _ ≤ 32 / U := div_le_div_of_nonneg_right hpi hU.le

theorem norm_dirichletPerronKernel_sub_naturalWeight_le
    {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n)
    (halpha : 0 < alpha) (halphaUpper : alpha ≤ 2)
    (hU : 0 < U) :
    ‖dirichletPerronKernel ((x : ℝ) / n) alpha U -
      (dirichletPerronNaturalWeight x n : ℂ)‖ ≤
      dirichletPerronNearError x U n +
        32 * (((x : ℝ) / n) ^ alpha) / U := by
  by_cases hne : n = x
  · subst n
    have hxR0 : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    have hendpoint :=
      norm_dirichletPerronKernel_one_sub_half_le halpha hU
    have hbound := endpoint_constant_le halphaUpper hU
    simpa [dirichletPerronNaturalWeight_self hx, dirichletPerronNearError, hxR0] using
      hendpoint.trans hbound
  · by_cases hLower : (x : ℝ) / 2 < (n : ℝ)
    · by_cases hUpper : (n : ℝ) < 2 * x
      · have hcentral :=
          norm_dirichletPerronKernel_sub_naturalWeight_central_le
            hx hn hLower hUpper hne halpha halphaUpper hU
        rw [dirichletPerronNearError,
          if_pos ⟨hn, hLower, hUpper, hne⟩]
        exact hcentral.trans <| add_le_add (le_refl _)
          (central_constant_le_ratio_power hx hn hUpper
            halpha halphaUpper hU)
      · have hOuter :
          (n : ℝ) ≤ (x : ℝ) / 2 ∨ 2 * x ≤ (n : ℝ) :=
          Or.inr (le_of_not_gt hUpper)
        have houter :=
          norm_dirichletPerronKernel_sub_naturalWeight_outer_le
            hx hn hOuter halpha hU
        rw [dirichletPerronNearError, if_neg (by
          intro h
          exact hUpper h.2.2.1)]
        have hyNonneg : (0 : ℝ) ≤ ((x : ℝ) / n) ^ alpha :=
          Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
        exact houter.trans (by
          simp only [zero_add]
          have hfactor : (1 : ℝ) ≤ 32 := by norm_num
          calc
            ((x : ℝ) / n) ^ alpha / U =
                1 * (((x : ℝ) / n) ^ alpha / U) := by ring
            _ ≤ 32 * (((x : ℝ) / n) ^ alpha / U) :=
              mul_le_mul_of_nonneg_right hfactor
                (div_nonneg hyNonneg hU.le)
            _ = 32 * ((x : ℝ) / n) ^ alpha / U := by ring)
    · have hOuter :
        (n : ℝ) ≤ (x : ℝ) / 2 ∨ 2 * x ≤ (n : ℝ) :=
        Or.inl (le_of_not_gt hLower)
      have houter :=
        norm_dirichletPerronKernel_sub_naturalWeight_outer_le
          hx hn hOuter halpha hU
      rw [dirichletPerronNearError, if_neg (by
        intro h
        exact hLower h.2.1)]
      have hyNonneg : (0 : ℝ) ≤ ((x : ℝ) / n) ^ alpha :=
        Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
      exact houter.trans (by
        simp only [zero_add]
        have hfactor : (1 : ℝ) ≤ 32 := by norm_num
        calc
          ((x : ℝ) / n) ^ alpha / U =
              1 * (((x : ℝ) / n) ^ alpha / U) := by ring
          _ ≤ 32 * (((x : ℝ) / n) ^ alpha / U) :=
            mul_le_mul_of_nonneg_right hfactor
              (div_nonneg hyNonneg hU.le)
          _ = 32 * ((x : ℝ) / n) ^ alpha / U := by ring)

noncomputable def dirichletPerronStarredSum
    (a : ℕ → ℂ) (x : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 x, a n) + (1 / 2 : ℂ) * a x

noncomputable def dirichletPerronNearMass
    (a : ℕ → ℂ) (x : ℕ) (U : ℝ) : ℝ :=
  ∑' n : ℕ, ‖a n‖ * dirichletPerronNearError x U n

noncomputable def dirichletPerronCoefficientMass
    (a : ℕ → ℂ) (alpha : ℝ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term a (alpha : ℂ) n‖

noncomputable def dirichletPerronIntegral
    (a : ℕ → ℂ) (y alpha U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -U..U,
      LSeries a ((alpha : ℂ) + t * I) *
        (y : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)

theorem cpow_div_of_pos
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x / y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (y : ℂ) ^ s := by
  apply (eq_div_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))).2
  rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg hx.le hy.le) hy.le,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ hy.ne']

theorem norm_perron_series_term_le
    {a : ℕ → ℂ} {x : ℕ} {alpha : ℝ}
    (hx : 0 < x) (halpha : 0 < alpha) (n : ℕ) (t : ℝ) :
    ‖LSeries.term a ((alpha : ℂ) + t * I) n *
        (x : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)‖ ≤
      ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha) := by
  let s : ℂ := (alpha : ℂ) + t * I
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hsRe : s.re = alpha := by simp [s]
  have hsNorm : alpha ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    simpa [hsRe, abs_of_pos halpha] using h
  have hsNormPos : 0 < ‖s‖ := halpha.trans_le hsNorm
  have hterm : ‖LSeries.term a s n‖ = ‖LSeries.term a (alpha : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq, hsRe, Complex.ofReal_re]
  have hxPow : ‖(x : ℂ) ^ s‖ = (x : ℝ) ^ alpha := by
    simpa [hsRe] using Complex.norm_cpow_eq_rpow_re_of_pos hxR s
  have hpowNonneg : 0 ≤ (x : ℝ) ^ alpha := Real.rpow_nonneg hxR.le _
  have hdiv : (x : ℝ) ^ alpha / ‖s‖ ≤ (x : ℝ) ^ alpha / alpha :=
    div_le_div_of_nonneg_left hpowNonneg halpha hsNorm
  change ‖LSeries.term a s n * (x : ℂ) ^ s / s‖ ≤ _
  rw [norm_div, norm_mul, hterm, hxPow]
  calc
    ‖LSeries.term a (alpha : ℂ) n‖ * (x : ℝ) ^ alpha / ‖s‖ =
        ‖LSeries.term a (alpha : ℂ) n‖ *
          ((x : ℝ) ^ alpha / ‖s‖) := by ring
    _ ≤ ‖LSeries.term a (alpha : ℂ) n‖ *
          ((x : ℝ) ^ alpha / alpha) :=
      mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)

theorem integral_perron_series_term_eq
    {a : ℕ → ℂ} {x n : ℕ} {alpha U : ℝ}
    (hx : 0 < x) (hn : 0 < n) :
    (∫ t in -U..U,
      LSeries.term a ((alpha : ℂ) + t * I) n *
        (x : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)) =
      a n * (∫ t in -U..U,
        (((x : ℝ) / n : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change LSeries.term a ((alpha : ℂ) + t * I) n *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I) =
    a n * ((((x : ℝ) / n : ℝ) : ℂ) ^ ((alpha : ℂ) + t * I) /
      ((alpha : ℂ) + t * I))
  rw [LSeries.term_of_ne_zero hn.ne', cpow_div_of_pos hxR hnR]
  simp only [Complex.ofReal_natCast]
  ring

theorem hasSum_perron_kernel_integrals
    {a : ℕ → ℂ} {x : ℕ} {alpha U : ℝ}
    (hsum : LSeriesSummable a (alpha : ℂ))
    (hx : 0 < x) (halpha : 0 < alpha) :
    HasSum (fun n : ℕ => if n = 0 then 0 else
      a n * dirichletPerronKernel ((x : ℝ) / n) alpha U)
        (dirichletPerronIntegral a x alpha U) := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term a ((alpha : ℂ) + t * I) n *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I)
  let G : ℝ → ℂ := fun t =>
    LSeries a ((alpha : ℂ) + t * I) *
      (x : ℂ) ^ ((alpha : ℂ) + t * I) /
        ((alpha : ℂ) + t * I)
  let bound : ℕ → ℝ → ℝ := fun n _ =>
    ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha)
  have hnorm : Summable fun n : ℕ => ‖LSeries.term a (alpha : ℂ) n‖ := hsum.norm
  have hboundSummable : Summable fun n : ℕ =>
      ‖LSeries.term a (alpha : ℂ) n‖ * ((x : ℝ) ^ alpha / alpha) :=
    hnorm.mul_right _
  have hinterchange : HasSum (fun n : ℕ => ∫ t in -U..U, F n t)
      (∫ t in -U..U, G t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simpa [F] using
          (continuous_const.aestronglyMeasurable :
            AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ))).restrict
      · have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hxR : (0 : ℝ) < x := by exact_mod_cast hx
        have hs : Continuous fun t : ℝ => (alpha : ℂ) + t * I := by fun_prop
        have hsne : ∀ t : ℝ, (alpha : ℂ) + t * I ≠ 0 := by
          intro t ht
          have hre := congrArg Complex.re ht
          simp at hre
          linarith
        have hnPow : Continuous fun t : ℝ =>
            (n : ℂ) ^ ((alpha : ℂ) + t * I) := by
          exact continuous_const.cpow hs fun _ => by
            simpa only [← Complex.ofReal_natCast] using
              Complex.ofReal_mem_slitPlane.mpr hnR
        have hnPowNe : ∀ t : ℝ,
            (n : ℂ) ^ ((alpha : ℂ) + t * I) ≠ 0 := by
          intro t
          exact Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
            Nat.cast_ne_zero.mpr hn
        have hxPow : Continuous fun t : ℝ =>
            (x : ℂ) ^ ((alpha : ℂ) + t * I) := by
          exact continuous_const.cpow hs fun _ => by
            simpa only [← Complex.ofReal_natCast] using
              Complex.ofReal_mem_slitPlane.mpr hxR
        have hterm : Continuous fun t : ℝ =>
            a n / (n : ℂ) ^ ((alpha : ℂ) + t * I) :=
          continuous_const.div hnPow hnPowNe
        exact (show Continuous (F n) by
          simp only [F, LSeries.term_of_ne_zero hn]
          exact (hterm.mul hxPow).div hs hsne).aestronglyMeasurable
    · intro n
      exact ae_of_all _ fun t _ => norm_perron_series_term_le hx halpha n t
    · exact ae_of_all _ fun _ _ => hboundSummable
    · simpa only [bound, tsum_mul_right] using
        (intervalIntegrable_const : IntervalIntegrable
          (fun _ : ℝ =>
            (∑' n : ℕ, ‖LSeries.term a (alpha : ℂ) n‖) *
              ((x : ℝ) ^ alpha / alpha)) volume (-U) U)
    · exact ae_of_all _ fun t _ => by
        have htSum : LSeriesSummable a ((alpha : ℂ) + t * I) :=
          hsum.of_re_le_re (by simp)
        let K : ℂ := (x : ℂ) ^ ((alpha : ℂ) + t * I) /
          ((alpha : ℂ) + t * I)
        have hG : G t = LSeries a ((alpha : ℂ) + t * I) * K := by
          dsimp [G, K]
          ring
        rw [hG]
        exact (htSum.LSeriesHasSum.mul_right K).congr_fun fun n => by
          dsimp [F, K]
          ring
  have hscaled := hinterchange.mul_left (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  rw [dirichletPerronIntegral]
  refine hscaled.congr_fun ?_
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F]
  · rw [if_neg hn]
    rw [integral_perron_series_term_eq hx (Nat.pos_of_ne_zero hn)]
    rw [dirichletPerronKernel]
    ring

theorem tsum_naturalWeight_eq_starredSum
    {a : ℕ → ℂ} {x : ℕ} (hx : 0 < x) :
    (∑' n : ℕ, if n = 0 then 0 else
      a n * (dirichletPerronNaturalWeight x n : ℂ)) =
        dirichletPerronStarredSum a x := by
  rw [tsum_eq_sum (s := Finset.Ico 1 (x + 1)) (by
    intro n hn
    have hnot : ¬(1 ≤ n ∧ n < x + 1) := by
      simpa only [Finset.mem_Ico] using hn
    by_cases hnZero : n = 0
    · simp [hnZero]
    · have hnx : x < n := by omega
      simp [hnZero, dirichletPerronNaturalWeight,
        not_lt_of_ge hnx.le, ne_of_gt hnx])]
  rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hx.ne')]
  rw [dirichletPerronStarredSum]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    have hmem := Finset.mem_Ico.mp hn
    have hnZero : n ≠ 0 := by omega
    simp [dirichletPerronNaturalWeight, hnZero, hmem.2]
  · simp [dirichletPerronNaturalWeight, hx.ne']
    ring

theorem summable_perron_nearMass
    (a : ℕ → ℂ) (x : ℕ) (U : ℝ) :
    Summable fun n : ℕ => ‖a n‖ * dirichletPerronNearError x U n := by
  refine summable_of_ne_finset_zero (s := Finset.range (2 * x)) ?_
  intro n hn
  have hnLower : 2 * x ≤ n := by simpa using hn
  have hnLowerR : (2 : ℝ) * x ≤ n := by exact_mod_cast hnLower
  rw [dirichletPerronNearError, if_neg]
  · simp
  · intro h
    exact (not_lt_of_ge hnLowerR) h.2.2.1

theorem ratio_mass_identity
    {a : ℕ → ℂ} {x n : ℕ} {alpha U : ℝ} (hn : 0 < n) :
    ‖a n‖ * (32 * (((x : ℝ) / n) ^ alpha) / U) =
      (32 * (x : ℝ) ^ alpha / U) *
        ‖LSeries.term a (alpha : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.ofReal_re,
    Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

theorem intervalIntegrable_dirichletPerronLSeriesIntegrand
    {a : ℕ → ℂ} {y alpha U : ℝ}
    (hsum : LSeriesSummable a (alpha : ℂ))
    (hy : 0 < y) (halpha : 0 < alpha) :
    IntervalIntegrable
      (fun t : ℝ =>
        LSeries a ((alpha : ℂ) + t * I) *
          (y : ℂ) ^ ((alpha : ℂ) + t * I) /
            ((alpha : ℂ) + t * I))
      volume (-U) U := by
  let s : ℝ → ℂ := fun t => (alpha : ℂ) + t * I
  have hs : Continuous s := by fun_prop
  have hsne (t : ℝ) : s t ≠ 0 := by
    intro ht
    exact halpha.ne' (by simpa [s] using congrArg Complex.re ht)
  have htermContinuous (n : ℕ) :
      Continuous fun t : ℝ => LSeries.term a (s t) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using
        (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
    · have hnReal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hpow : Continuous fun t : ℝ => (n : ℂ) ^ s t := by
        exact continuous_const.cpow hs fun _ => by
          simpa only [← Complex.ofReal_natCast] using
            Complex.ofReal_mem_slitPlane.mpr hnReal
      have hpowNe (t : ℝ) : (n : ℂ) ^ s t ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr <| Or.inl <|
          Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term_of_ne_zero hn]
      exact continuous_const.div hpow hpowNe
  have hLMeasurable : AEStronglyMeasurable
      (fun t : ℝ => LSeries a (s t))
      (volume.restrict (Set.uIoc (-U) U)) := by
    have hmeas : AEMeasurable
        (fun t : ℝ => ∑' n : ℕ, LSeries.term a (s t) n)
        (volume.restrict (Set.uIoc (-U) U)) :=
      AEMeasurable.tsum fun n => (htermContinuous n).aemeasurable
    simpa only [LSeries] using hmeas.aestronglyMeasurable
  have hyPow : Continuous fun t : ℝ => (y : ℂ) ^ s t :=
    continuous_const.cpow hs fun _ =>
      Complex.ofReal_mem_slitPlane.mpr hy
  have hscalar : Continuous fun t : ℝ => (y : ℂ) ^ s t / s t :=
    hyPow.div hs hsne
  have hintegrandMeasurable : AEStronglyMeasurable
      (fun t : ℝ => LSeries a (s t) * (y : ℂ) ^ s t / s t)
      (volume.restrict (Set.uIoc (-U) U)) := by
    convert hLMeasurable.mul hscalar.aestronglyMeasurable using 1
    ext t
    simp only [Pi.mul_apply]
    ring
  let M : ℝ :=
    dirichletPerronCoefficientMass a alpha * (y ^ alpha / alpha)
  have hmassNonneg : 0 ≤ dirichletPerronCoefficientMass a alpha :=
    tsum_nonneg fun _ => norm_nonneg _
  have hbound (t : ℝ) :
      ‖LSeries a (s t) * (y : ℂ) ^ s t / s t‖ ≤ M := by
    have hsRe : (s t).re = alpha := by simp [s]
    have hline : LSeriesSummable a (s t) :=
      hsum.of_re_le_re (by simp [s])
    have hL : ‖LSeries a (s t)‖ ≤
        dirichletPerronCoefficientMass a alpha := by
      calc
        ‖LSeries a (s t)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (s t) n‖ :=
          norm_tsum_le_tsum_norm hline.norm
        _ = dirichletPerronCoefficientMass a alpha := by
          rw [dirichletPerronCoefficientMass]
          apply tsum_congr
          intro n
          simp only [LSeries.norm_term_eq, hsRe, Complex.ofReal_re]
    have hsNorm : alpha ≤ ‖s t‖ := by
      have h := Complex.abs_re_le_norm (s t)
      simpa [hsRe, abs_of_pos halpha] using h
    have hyNorm : ‖(y : ℂ) ^ s t / s t‖ ≤ y ^ alpha / alpha := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy, hsRe]
      exact div_le_div_of_nonneg_left
        (Real.rpow_nonneg hy.le alpha) halpha hsNorm
    rw [show LSeries a (s t) * (y : ℂ) ^ s t / s t =
        LSeries a (s t) * ((y : ℂ) ^ s t / s t) by ring,
      norm_mul]
    dsimp [M]
    calc
      ‖LSeries a (s t)‖ * ‖(y : ℂ) ^ s t / s t‖ ≤
          dirichletPerronCoefficientMass a alpha *
            ‖(y : ℂ) ^ s t / s t‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ dirichletPerronCoefficientMass a alpha *
          (y ^ alpha / alpha) :=
        mul_le_mul_of_nonneg_left hyNorm hmassNonneg
  change IntervalIntegrable
    (fun t : ℝ => LSeries a (s t) * (y : ℂ) ^ s t / s t)
    volume (-U) U
  exact intervalIntegrable_const.mono_fun' hintegrandMeasurable
    (ae_restrict_of_forall_mem measurableSet_uIoc fun t _ => hbound t)

theorem norm_dirichletPerronStarredSum_sub_integral_le
    {a : ℕ → ℂ} {x : ℕ} {alpha U : ℝ}
    (hsum : LSeriesSummable a (alpha : ℂ))
    (hx : 0 < x) (halpha : 0 < alpha)
    (halphaUpper : alpha ≤ 2) (hU : 0 < U) :
    ‖dirichletPerronStarredSum a x -
      dirichletPerronIntegral a x alpha U‖ ≤
      dirichletPerronNearMass a x U +
        (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha := by
  let weighted : ℕ → ℂ := fun n => if n = 0 then 0 else
    a n * (dirichletPerronNaturalWeight x n : ℂ)
  let kernel : ℕ → ℂ := fun n => if n = 0 then 0 else
    a n * dirichletPerronKernel ((x : ℝ) / n) alpha U
  let majorant : ℕ → ℝ := fun n =>
    ‖a n‖ * dirichletPerronNearError x U n +
      (32 * (x : ℝ) ^ alpha / U) *
        ‖LSeries.term a (alpha : ℂ) n‖
  have hweighted : Summable weighted := by
    refine summable_of_ne_finset_zero (s := Finset.Ico 1 (x + 1)) ?_
    intro n hn
    have hnot : ¬(1 ≤ n ∧ n < x + 1) := by
      simpa only [Finset.mem_Ico] using hn
    by_cases hnZero : n = 0
    · simp [weighted, hnZero]
    · have hnx : x < n := by omega
      simp [weighted, hnZero, dirichletPerronNaturalWeight,
        not_lt_of_ge hnx.le, ne_of_gt hnx]
  have hkernelHasSum : HasSum kernel (dirichletPerronIntegral a x alpha U) := by
    simpa only [kernel] using hasSum_perron_kernel_integrals hsum hx halpha
  have hnear := summable_perron_nearMass a x U
  have hcoefficient : Summable fun n : ℕ =>
      (32 * (x : ℝ) ^ alpha / U) *
        ‖LSeries.term a (alpha : ℂ) n‖ :=
    hsum.norm.mul_left _
  have hmajorant : Summable majorant := hnear.add hcoefficient
  have hterm : ∀ n : ℕ, ‖weighted n - kernel n‖ ≤ majorant n := by
    intro n
    dsimp [weighted, kernel, majorant]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [dirichletPerronNearError]
    · have hnPos := Nat.pos_of_ne_zero hn
      simp only [if_neg hn]
      have hscalar := norm_dirichletPerronKernel_sub_naturalWeight_le
        hx hnPos halpha halphaUpper hU
      have hmul := mul_le_mul_of_nonneg_left hscalar (norm_nonneg (a n))
      rw [← norm_mul, mul_sub, norm_sub_rev] at hmul
      calc
        ‖a n * (dirichletPerronNaturalWeight x n : ℂ) -
            a n * dirichletPerronKernel ((x : ℝ) / n) alpha U‖
            ≤ ‖a n‖ * (dirichletPerronNearError x U n +
                32 * (((x : ℝ) / n) ^ alpha) / U) := hmul
        _ = ‖a n‖ * dirichletPerronNearError x U n +
            (32 * (x : ℝ) ^ alpha / U) *
              ‖LSeries.term a (alpha : ℂ) n‖ := by
          rw [mul_add, ratio_mass_identity hnPos]
  have herrorNorm : Summable fun n : ℕ => ‖weighted n - kernel n‖ :=
    hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hstar : ∑' n : ℕ, weighted n = dirichletPerronStarredSum a x := by
    simpa only [weighted] using tsum_naturalWeight_eq_starredSum (a := a) hx
  calc
    ‖dirichletPerronStarredSum a x -
        dirichletPerronIntegral a x alpha U‖ =
        ‖∑' n : ℕ, (weighted n - kernel n)‖ := by
      rw [← hstar, ← hkernelHasSum.tsum_eq,
        hweighted.tsum_sub hkernelHasSum.summable]
    _ ≤ ∑' n : ℕ, ‖weighted n - kernel n‖ :=
      norm_tsum_le_tsum_norm herrorNorm
    _ ≤ ∑' n : ℕ, majorant n :=
      herrorNorm.tsum_le_tsum hterm hmajorant
    _ = dirichletPerronNearMass a x U +
        (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha := by
      rw [hnear.tsum_add hcoefficient, tsum_mul_left]
      rfl

theorem sum_inv_abs_sub_lower (x : ℕ) :
    (∑ n ∈ Finset.Ico 1 x,
      |(x : ℝ) - n|⁻¹) = (harmonic (x - 1) : ℝ) := by
  calc
    (∑ n ∈ Finset.Ico 1 x, |(x : ℝ) - n|⁻¹) =
        ∑ n ∈ Finset.Ico 1 x, (((x - n : ℕ) : ℝ))⁻¹ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnx := (Finset.mem_Ico.mp hn).2.le
      have hnonneg : (0 : ℝ) ≤ (x : ℝ) - n :=
        sub_nonneg.mpr (by exact_mod_cast hnx)
      rw [abs_of_nonneg hnonneg, Nat.cast_sub hnx]
    _ = ∑ k ∈ Finset.Ico 1 x, ((k : ℝ))⁻¹ := by
      simpa using Finset.sum_Ico_reflect
        (fun k : ℕ => ((k : ℝ))⁻¹) 1 (m := x) (n := x) (Nat.le_succ x)
    _ = (harmonic (x - 1) : ℝ) := by
      by_cases hx : x = 0
      · simp [hx]
      have hxid : (x - 1) + 1 = x := by omega
      simpa [hxid] using sum_Ico_inv_eq_harmonic (x - 1)

theorem sum_inv_abs_sub_upper (x : ℕ) :
    (∑ n ∈ Finset.Ico (x + 1) (2 * x),
      |(x : ℝ) - n|⁻¹) = (harmonic (x - 1) : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [show x + 1 = 1 + x by omega, two_mul,
    ← Finset.sum_Ico_add (fun n : ℕ => |(x : ℝ) - n|⁻¹) 1 x x]
  have hxid : (x - 1) + 1 = x := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx)
  simp [harmonic_eq_sum_Icc, ← Finset.Ico_add_one_right_eq_Icc, hxid]

theorem tsum_inv_abs_sub_ne_le
    (x : ℕ) :
    (∑' n : ℕ,
      if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
        |(x : ℝ) - n|⁻¹ else 0) ≤
      2 * (harmonic x : ℝ) := by
  rw [tsum_eq_sum (s := Finset.Ico 1 (2 * x)) (by
    intro n hn
    have hnOut : n < 1 ∨ 2 * x ≤ n := by
      simp only [Finset.mem_Ico] at hn
      omega
    split_ifs with h
    · rcases hnOut with hnLow | hnHigh
      · omega
      · have hnHighReal : 2 * (x : ℝ) ≤ n := by
          exact_mod_cast hnHigh
        have hnot : ¬ (n : ℝ) < 2 * x := not_lt.mpr hnHighReal
        exact (hnot h.2.1).elim
    · rfl)]
  rw [← Finset.sum_filter]
  let S := (Finset.Ico 1 (2 * x)).filter fun n => n ≠ x
  have hfilter :
      (Finset.Ico 1 (2 * x)).filter
          (fun n : ℕ => 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x) = S := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro h
      exact ⟨h.1, h.2.2.2⟩
    · intro h
      have hnPos : 0 < n := by omega
      have hnUpper : (n : ℝ) < 2 * x := by exact_mod_cast h.1.2
      exact ⟨h.1, hnPos, hnUpper, h.2⟩
  have hsplit : S = Finset.Ico 1 x ∪ Finset.Ico (x + 1) (2 * x) := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    omega
  rw [hfilter, hsplit, Finset.sum_union]
  · rw [sum_inv_abs_sub_lower, sum_inv_abs_sub_upper]
    have hmono : (harmonic (x - 1) : ℝ) ≤ (harmonic x : ℝ) := by
      by_cases hx : x = 0
      · simp [hx]
      have hxid : x = (x - 1) + 1 := by omega
      have hharmonic :
          harmonic x = harmonic (x - 1) + ((x : ℚ))⁻¹ := by
        calc
          harmonic x = harmonic ((x - 1) + 1) := congrArg harmonic hxid
          _ = harmonic (x - 1) + (((x - 1 + 1 : ℕ) : ℚ))⁻¹ :=
            harmonic_succ (x - 1)
          _ = harmonic (x - 1) + ((x : ℚ))⁻¹ := by rw [← hxid]
      rw [hharmonic, Rat.cast_add]
      exact le_add_of_nonneg_right (by positivity)
    linarith
  · simp only [Finset.disjoint_left, Finset.mem_Ico]
    omega

theorem one_le_log_natCast_of_four_le
    {x : ℕ} (hx : 4 ≤ x) :
    (1 : ℝ) ≤ Real.log x := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9
  calc
    (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    _ = Real.log 4 := Real.log_four_eq.symm
    _ ≤ Real.log (x : ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hx)

theorem summable_dirichletPerronNearMass
    (a : ℕ → ℂ) (x : ℕ) (U : ℝ) :
    Summable fun n : ℕ => ‖a n‖ * dirichletPerronNearError x U n :=
  summable_perron_nearMass a x U

theorem summable_inv_abs_sub_ne (x : ℕ) :
    Summable fun n : ℕ =>
      if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
        |(x : ℝ) - n|⁻¹ else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.Ico 1 (2 * x)) ?_
  intro n hn
  rw [if_neg]
  intro h
  apply hn
  exact Finset.mem_Ico.mpr ⟨h.1, by exact_mod_cast h.2.1⟩

theorem dirichletPerronCoefficientMass_twist_vonMangoldt_le
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {sigma : ℝ} (hsigma : 1 < sigma) :
    dirichletPerronCoefficientMass
        ((fun n : ℕ => chi n) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤
      ∑' n : ℕ,
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
  let f : ℕ → ℂ :=
    (fun n : ℕ => chi n) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let g : ℕ → ℂ :=
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hf : LSeriesSummable f (sigma : ℂ) := by
    simpa [f] using
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi hsigma
  have hg : LSeriesSummable g (sigma : ℂ) := by
    simpa [g] using
      ArithmeticFunction.LSeriesSummable_vonMangoldt hsigma
  have hcoeff (n : ℕ) : ‖f n‖ ≤ ‖g n‖ := by
    simp only [f, g, Pi.mul_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (chi.norm_le_one (n : ZMod q)) (norm_nonneg _)).trans_eq
        (one_mul _)
  have hterm (n : ℕ) :
      ‖LSeries.term f (sigma : ℂ) n‖ ≤
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
    calc
      ‖LSeries.term f (sigma : ℂ) n‖ ≤
          ‖LSeries.term g (sigma : ℂ) n‖ :=
        LSeries.norm_term_le _ (hcoeff n)
      _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
        rw [LSeries.norm_term_eq]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ite_false, g, Complex.ofReal_re]
          rw [Complex.norm_of_nonneg
            ArithmeticFunction.vonMangoldt_nonneg]
  have hpositive : Summable fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := by
    exact hg.norm.congr fun n => by
      symm
      rw [LSeries.norm_term_eq]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ite_false, g, Complex.ofReal_re]
        rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact hf.norm.tsum_le_tsum hterm hpositive

theorem dirichletPerronNearMass_twist_vonMangoldt_le
    {q : ℕ} (chi : DirichletCharacter ℂ q)
    {x : ℕ} {U : ℝ} (hx : 4 ≤ x) (hU : 0 < U) :
    dirichletPerronNearMass
        ((fun n : ℕ => chi n) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) x U ≤
      32 * (x : ℝ) * Real.log x ^ 2 / U := by
  let a : ℕ → ℂ :=
    (fun n : ℕ => chi n) *
      fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let r : ℕ → ℝ := fun n =>
    if 0 < n ∧ (n : ℝ) < 2 * x ∧ n ≠ x then
      |(x : ℝ) - n|⁻¹ else 0
  let K : ℝ := 4 * (x : ℝ) * Real.log x / U
  have hxPos : 0 < x := by omega
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
  have hlogOne := one_le_log_natCast_of_four_le hx
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hpoint (n : ℕ) :
      ‖a n‖ * dirichletPerronNearError x U n ≤ K * r n := by
    rw [dirichletPerronNearError]
    split_ifs with hn
    · have hnPosReal : (0 : ℝ) < n := by exact_mod_cast hn.1
      have hnUpper : (n : ℝ) ≤ 2 * x := hn.2.2.1.le
      have hlogn : Real.log n ≤ Real.log (2 * (x : ℝ)) :=
        Real.log_le_log hnPosReal hnUpper
      have hlogTwoLe : Real.log 2 ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ x by omega))
      have hlogTwoX : Real.log (2 * (x : ℝ)) ≤
          2 * Real.log x := by
        rw [Real.log_mul (by norm_num) hxReal.ne']
        linarith
      have hcoeff : ‖a n‖ ≤ 2 * Real.log x := by
        calc
          ‖a n‖ = ‖chi n‖ * ArithmeticFunction.vonMangoldt n := by
            simp only [a, Pi.mul_apply, norm_mul]
            rw [Complex.norm_of_nonneg
              ArithmeticFunction.vonMangoldt_nonneg]
          _ ≤ ArithmeticFunction.vonMangoldt n := by
            simpa using mul_le_mul_of_nonneg_right
              (chi.norm_le_one (n : ZMod q))
              ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * (x : ℝ)) := hlogn
          _ ≤ 2 * Real.log x := hlogTwoX
      have hcastNe : (x : ℝ) ≠ (n : ℝ) := by
        exact_mod_cast hn.2.2.2.symm
      have habs : 0 < |(x : ℝ) - n| :=
        abs_pos.mpr (sub_ne_zero.mpr hcastNe)
      have hnearNonneg :
          0 ≤ min 1 (2 * (x : ℝ) /
            (U * |(x : ℝ) - n|)) := by
        exact le_min (by norm_num)
          (div_nonneg (by positivity) (mul_nonneg hU.le habs.le))
      have hnear :
          min 1 (2 * (x : ℝ) /
              (U * |(x : ℝ) - n|)) ≤
            2 * (x : ℝ) / (U * |(x : ℝ) - n|) :=
        min_le_right _ _
      have hr : r n = |(x : ℝ) - n|⁻¹ := by
        dsimp [r]
        rw [if_pos ⟨hn.1, hn.2.2.1, hn.2.2.2⟩]
      rw [hr]
      calc
        ‖a n‖ * min 1 (2 * (x : ℝ) /
            (U * |(x : ℝ) - n|)) ≤
            (2 * Real.log x) * min 1 (2 * (x : ℝ) /
              (U * |(x : ℝ) - n|)) :=
          mul_le_mul_of_nonneg_right hcoeff hnearNonneg
        _ ≤ (2 * Real.log x) *
            (2 * (x : ℝ) / (U * |(x : ℝ) - n|)) :=
          mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = K * |(x : ℝ) - n|⁻¹ := by
          dsimp [K]
          field_simp [hU.ne', habs.ne']
          ring
    · simp only [mul_zero]
      exact mul_nonneg hK (by
        dsimp [r]
        split_ifs
        · positivity
        · rfl)
  have hleft := summable_dirichletPerronNearMass a x U
  have hright : Summable fun n : ℕ => K * r n :=
    (summable_inv_abs_sub_ne x).mul_left K
  have hrBound : (∑' n : ℕ, r n) ≤ 2 * (harmonic x : ℝ) := by
    simpa [r] using tsum_inv_abs_sub_ne_le x
  have hHarmonic : (harmonic x : ℝ) ≤ 2 * Real.log x := by
    have hraw : (harmonic x : ℝ) ≤ 1 + Real.log x :=
      harmonic_le_one_add_log x
    linarith
  change (∑' n : ℕ, ‖a n‖ * dirichletPerronNearError x U n) ≤ _
  calc
    (∑' n : ℕ, ‖a n‖ * dirichletPerronNearError x U n) ≤
        ∑' n : ℕ, K * r n :=
      hleft.tsum_le_tsum hpoint hright
    _ = K * ∑' n : ℕ, r n := tsum_mul_left
    _ ≤ K * (2 * (harmonic x : ℝ)) :=
      mul_le_mul_of_nonneg_left hrBound hK
    _ ≤ K * (4 * Real.log x) := by
      apply mul_le_mul_of_nonneg_left _ hK
      linarith
    _ = 16 * (x : ℝ) * Real.log x ^ 2 / U := by
      dsimp [K]
      ring
    _ ≤ 32 * (x : ℝ) * Real.log x ^ 2 / U := by
      have hbase : 0 ≤ (x : ℝ) * Real.log x ^ 2 / U := by positivity
      calc
        16 * (x : ℝ) * Real.log x ^ 2 / U =
            16 * ((x : ℝ) * Real.log x ^ 2 / U) := by ring
        _ ≤ 32 * ((x : ℝ) * Real.log x ^ 2 / U) :=
          mul_le_mul_of_nonneg_right (by norm_num) hbase
        _ = 32 * (x : ℝ) * Real.log x ^ 2 / U := by ring

theorem
    exists_nat_dirichletPerronCoefficientMass_twist_vonMangoldt_le :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {q : ℕ} (chi : DirichletCharacter ℂ q)
        {x : ℕ}, 4 ≤ x →
          dirichletPerronCoefficientMass
              ((fun n : ℕ => chi n) *
                fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
              (1 + 1 / Real.log x) ≤
            B * Real.log x := by
  rcases exists_pos_vonMangoldt_tsum_lt_inv_sub_one_add with
    ⟨C, hC, hsource⟩
  let B : ℕ := ⌈C⌉₊ + 2
  refine ⟨B, by simp [B], ?_⟩
  intro q chi x hx
  have hxPos : 0 < x := by omega
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9
  have hlogStrict : (1 : ℝ) < Real.log x := by
    calc
      (1 : ℝ) < 2 * Real.log 2 := by linarith
      _ = Real.log 4 := Real.log_four_eq.symm
      _ ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  let sigma : ℝ := 1 + 1 / Real.log x
  have hsigmaOne : 1 < sigma := by
    dsimp [sigma]
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have hsigmaTwo : sigma < 2 := by
    have hinv : 1 / Real.log x < 1 :=
      (div_lt_one (by linarith : 0 < Real.log x)).2 hlogStrict
    dsimp [sigma]
    linarith
  have hmass :=
    dirichletPerronCoefficientMass_twist_vonMangoldt_le chi hsigmaOne
  have hraw := hsource sigma hsigmaOne hsigmaTwo
  have hinverse : (sigma - 1)⁻¹ = Real.log x := by
    dsimp [sigma]
    field_simp [ne_of_gt (show 0 < Real.log x by linarith)]
    ring
  rw [hinverse] at hraw
  have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hlogOne : (1 : ℝ) ≤ Real.log x := hlogStrict.le
  have hprod :
      0 ≤ ((⌈C⌉₊ : ℝ) + 1) * (Real.log x - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hlogOne)
  change dirichletPerronCoefficientMass
      ((fun n : ℕ => chi n) *
        fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤ _
  calc
    dirichletPerronCoefficientMass
        ((fun n : ℕ => chi n) *
          fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) sigma ≤
        ∑' n : ℕ,
          ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ sigma := hmass
    _ ≤ Real.log x + C := hraw.le
    _ ≤ (B : ℝ) * Real.log x := by
      dsimp [B]
      push_cast
      nlinarith

end PrimeGap186
