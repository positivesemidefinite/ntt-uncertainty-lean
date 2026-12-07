/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.OrdinaryConductorSplit

/-! The two primitive-character estimates that suffice for the all-moduli
Bombieri–Vinogradov bound, with their original conductor and logarithmic cutoffs. -/

noncomputable section
namespace PrimeGap186
open scoped BigOperators
open Filter


noncomputable def siegelWalfiszConductorCutoff
    (D : ℝ) (x : ℕ) : ℕ :=
  Nat.floor (Real.log (x : ℝ) ^ D)

theorem natCast_siegelWalfiszConductorCutoff_le
    (D : ℝ) (x : ℕ) :
    ((siegelWalfiszConductorCutoff D x : ℕ) : ℝ) ≤
      Real.log (x : ℝ) ^ D := by
  unfold siegelWalfiszConductorCutoff
  exact Nat.floor_le
    (Real.rpow_nonneg (Real.log_natCast_nonneg x) D)

noncomputable def vaughanCubeRoot (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 3 : ℝ)

theorem vaughanCubeRoot_nonneg (x : ℕ) :
    0 ≤ vaughanCubeRoot x :=
  Real.rpow_nonneg (Nat.cast_nonneg x) _

theorem one_le_log_natCast {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ Real.log (x : ℝ) := by
  have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
    (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  calc
    (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    _ = Real.log 4 := Real.log_four_eq.symm
    _ ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hx

noncomputable def vaughanPrimitiveMeanHighLogCoefficient : ℝ :=
  2 * (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) *
    (1 / 3 + 3 / (2 * Real.log 2))

theorem vaughanPrimitiveMeanHighLogCoefficient_pos :
    0 < vaughanPrimitiveMeanHighLogCoefficient := by
  unfold vaughanPrimitiveMeanHighLogCoefficient
  positivity

theorem exists_log_rpow_natCast_le_rpow
    (r s : ℝ) (hs : 0 < s) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧ ∀ x : ℕ, X0 ≤ x →
      Real.rpow (Real.log (x : ℝ)) r ≤ Real.rpow (x : ℝ) s := by
  have hlittle := isLittleO_log_rpow_rpow_atTop r hs
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    hlittle.eventuallyLE
  rw [Filter.eventually_atTop] at hnat
  obtain ⟨N, hN⟩ := hnat
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro x hx
  have hNx : N ≤ x := (le_max_right 4 N).trans hx
  have hx4 : 4 ≤ x := (le_max_left 4 N).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogNonneg : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  simpa [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlogNonneg r),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le s)] using hN x hNx

theorem vaughanCubeRoot_sq_eq_rpow_two_thirds
    {x : ℕ} (hx : 1 ≤ x) :
    vaughanCubeRoot x ^ 2 = Real.rpow (x : ℝ) (2 / 3 : ℝ) := by
  have hxpos : (0 : ℝ) < x := by positivity
  norm_num [vaughanCubeRoot, Real.rpow_eq_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul hxpos.le]

theorem sqrt_sqrt_natCast_eq_rpow_one_fourth
    {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (Real.sqrt (x : ℝ)) =
      Real.rpow (x : ℝ) (1 / 4 : ℝ) := by
  have hxpos : (0 : ℝ) < x := by positivity
  norm_num [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]

theorem vaughanCubeRoot_sq_mul_sqrt_le_rpow_eleven_twelfths
    {x Q : ℕ} (hx : 1 ≤ x)
    (hQ : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    vaughanCubeRoot x ^ 2 * Real.sqrt (Q : ℝ) ≤
      Real.rpow (x : ℝ) (11 / 12 : ℝ) := by
  calc
    _ ≤ vaughanCubeRoot x ^ 2 * Real.sqrt (Real.sqrt (x : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (sq_nonneg _)
    _ = Real.rpow (x : ℝ) (11 / 12 : ℝ) := by
      rw [vaughanCubeRoot_sq_eq_rpow_two_thirds hx,
        sqrt_sqrt_natCast_eq_rpow_one_fourth hx]
      norm_num [← Real.rpow_add (show (0 : ℝ) < x by positivity)]

theorem sqrt_mul_vaughanCubeRoot_eq_rpow_five_sixths
    {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (x : ℝ) * vaughanCubeRoot x =
      Real.rpow (x : ℝ) (5 / 6 : ℝ) := by
  norm_num [vaughanCubeRoot, Real.sqrt_eq_rpow,
    ← Real.rpow_add (show (0 : ℝ) < x by positivity)]

noncomputable def vaughanPrimitiveMeanAbelEnvelope
    (x : ℕ) (Q1 Q : ℝ) : ℝ :=
  4 * (x : ℝ) / Q1 +
    4 * Real.sqrt (x : ℝ) * Q +
    18 * vaughanCubeRoot x ^ 2 * Real.sqrt Q +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
      Real.log (Real.exp 1 * Q / Q1)

theorem log_exp_mul_sqrt_lt_five_fourths_mul_log
    {x : ℝ} (hx : 4 ≤ x) :
    Real.log (Real.exp 1 * Real.sqrt x) <
      (5 / 4 : ℝ) * Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hlogTwo : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;>
      norm_num
  have hlogFour : (4 / 3 : ℝ) < Real.log 4 := by
    calc
      (4 / 3 : ℝ) = 2 * (2 / 3) := by ring
      _ < 2 * Real.log 2 := by nlinarith
      _ = Real.log 4 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num)]
        ring
  have hfour : (4 : ℝ) < 3 * Real.log x := by
    nlinarith
  rw [Real.log_mul (Real.exp_ne_zero 1) (Real.sqrt_pos.2 hx0).ne',
    Real.log_exp, Real.log_sqrt hx0.le]
  nlinarith

theorem four_mul_one_add_log_lt_five_mul_log_of_le_sqrt
    {x K : ℕ} (hx : 4 ≤ x) (hK : 0 < K)
    (hKsqrt : (K : ℝ) ≤ Real.sqrt (x : ℝ)) :
    4 * (1 + Real.log (K : ℝ)) <
      5 * Real.log (x : ℝ) := by
  have hx0 : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hsource := log_exp_mul_sqrt_lt_five_fourths_mul_log
    (show (4 : ℝ) ≤ x by exact_mod_cast hx)
  rw [Real.log_mul (Real.exp_ne_zero 1) (Real.sqrt_pos.2 hx0).ne',
    Real.log_exp, Real.log_sqrt hx0.le] at hsource
  have hK0 : (0 : ℝ) < K := by
    exact_mod_cast hK
  have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.sqrt (x : ℝ)) :=
    Real.log_le_log hK0 hKsqrt
  rw [Real.log_sqrt hx0.le] at hlogK
  nlinarith

noncomputable def vaughanProgressionMeanLogPower
    (x : ℕ) : ℝ :=
  Real.log (x : ℝ) ^ 4 * Real.sqrt (Real.log (x : ℝ))

theorem vaughanProgressionMeanLogPower_nonneg (x : ℕ) :
    0 ≤ vaughanProgressionMeanLogPower x := by
  unfold vaughanProgressionMeanLogPower
  positivity

noncomputable def akbaryHambrookBilinearConstant : ℝ :=
  2 / Real.pi *
    (2 + Real.log (Real.log 2 / Real.log (4 / 3 : ℝ))) /
      Real.log 2

theorem akbaryHambrookBilinearConstant_pos : 0 < akbaryHambrookBilinearConstant := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogFourThirds : 0 < Real.log (4 / 3 : ℝ) :=
    Real.log_pos (by norm_num)
  have hlogCompare : Real.log (4 / 3 : ℝ) < Real.log 2 :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  have hratio : 1 < Real.log 2 / Real.log (4 / 3 : ℝ) :=
    (one_lt_div hlogFourThirds).2 hlogCompare
  have hlogRatio : 0 <
      Real.log (Real.log 2 / Real.log (4 / 3 : ℝ)) :=
    Real.log_pos hratio
  unfold akbaryHambrookBilinearConstant
  positivity

theorem vaughanProgressionMeanLogPower_le_log_pow_five
    {x : ℕ} (hx : 4 ≤ x) :
    vaughanProgressionMeanLogPower x ≤
      Real.log (x : ℝ) ^ 5 := by
  have hlog := one_le_log_natCast hx
  have hsqrt : Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr hlog)
  unfold vaughanProgressionMeanLogPower
  calc
    Real.log (x : ℝ) ^ 4 * Real.sqrt (Real.log (x : ℝ)) ≤
        Real.log (x : ℝ) ^ 4 * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = Real.log (x : ℝ) ^ 5 := by ring

noncomputable def vaughanFourthBlockConstant (A : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.sqrt A * akbaryHambrookBilinearConstant / Real.sqrt 3

theorem one_le_siegelWalfiszConductorCutoff
    {D : ℝ} (hD : 0 < D) {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ siegelWalfiszConductorCutoff D x := by
  unfold siegelWalfiszConductorCutoff
  exact (Nat.one_le_floor_iff _).2
    (Real.one_le_rpow (one_le_log_natCast hx) hD.le)

theorem vaughanPrimitiveMeanElementaryCorrection_le_abelEnvelope
    (x Q : ℕ) (Q1 : ℝ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ (Q : ℝ)) :
    (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
        vaughanProgressionMeanLogPower x := by
  have hxone : (1 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (show 1 ≤ x by omega)
  have hxpos : (0 : ℝ) < (x : ℝ) := zero_lt_one.trans_le hxone
  have hQone : (1 : ℝ) ≤ (Q : ℝ) := hQ1.trans hQ
  have hQnonneg : (0 : ℝ) ≤ (Q : ℝ) := zero_le_one.trans hQone
  have hsqrt_le_x : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hxpos.le
    · nlinarith
  have hQleX : (Q : ℝ) ≤ (x : ℝ) := hQsqrt.trans hsqrt_le_x
  have hprod_one : (1 : ℝ) ≤ ((Q * x : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith
  have hprod_le : ((Q * x : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by
    rw [Nat.cast_mul]
    nlinarith
  have hlogX_nonneg : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hxone
  have hlogProd_nonneg : 0 ≤ Real.log ((Q * x : ℕ) : ℝ) :=
    Real.log_nonneg hprod_one
  have hlogProd_le :
      Real.log ((Q * x : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    calc
      Real.log ((Q * x : ℕ) : ℝ) ≤ Real.log ((x : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hprod_le
      _ = 2 * Real.log (x : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogSq :
      Real.log ((Q * x : ℕ) : ℝ) ^ 2 ≤
        4 * Real.log (x : ℝ) ^ 2 := by
    have hsquares := (sq_le_sq₀ hlogProd_nonneg (by positivity :
      0 ≤ 2 * Real.log (x : ℝ))).2 hlogProd_le
    nlinarith
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx
  have hlogSq_le_fourth :
      Real.log (x : ℝ) ^ 2 ≤ Real.log (x : ℝ) ^ 4 := by
    calc
      Real.log (x : ℝ) ^ 2 = Real.log (x : ℝ) ^ 2 * 1 := by ring
      _ ≤ Real.log (x : ℝ) ^ 2 * Real.log (x : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hlogOne)
          (sq_nonneg (Real.log (x : ℝ)))
      _ = Real.log (x : ℝ) ^ 4 := by ring
  have hsqrtLogOne : 1 ≤ Real.sqrt (Real.log (x : ℝ)) :=
    Real.one_le_sqrt.mpr hlogOne
  have hlogSq_le_L9 :
      Real.log (x : ℝ) ^ 2 ≤
        vaughanProgressionMeanLogPower x := by
    unfold vaughanProgressionMeanLogPower
    calc
      Real.log (x : ℝ) ^ 2 ≤ Real.log (x : ℝ) ^ 4 := hlogSq_le_fourth
      _ = Real.log (x : ℝ) ^ 4 * 1 := by ring
      _ ≤ Real.log (x : ℝ) ^ 4 *
          Real.sqrt (Real.log (x : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hsqrtLogOne (by positivity)
  have hsqrtXOne : 1 ≤ Real.sqrt (x : ℝ) := Real.one_le_sqrt.mpr hxone
  have hL9nonneg := vaughanProgressionMeanLogPower_nonneg x
  have hlogSq_le_sqrt_L9 :
      Real.log (x : ℝ) ^ 2 ≤ Real.sqrt (x : ℝ) *
        vaughanProgressionMeanLogPower x := by
    calc
      Real.log (x : ℝ) ^ 2 ≤
          vaughanProgressionMeanLogPower x := hlogSq_le_L9
      _ = 1 * vaughanProgressionMeanLogPower x := by ring
      _ ≤ Real.sqrt (x : ℝ) *
          vaughanProgressionMeanLogPower x :=
        mul_le_mul_of_nonneg_right hsqrtXOne hL9nonneg
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hexpQ : (Q : ℝ) ≤ Real.exp 1 * (Q : ℝ) := by
    calc
      (Q : ℝ) = 1 * (Q : ℝ) := by ring
      _ ≤ Real.exp 1 * (Q : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num)) hQnonneg
  have hratioOne : 1 ≤ Real.exp 1 * (Q : ℝ) / Q1 := by
    apply (le_div_iff₀ hQ1pos).2
    simpa using hQ.trans hexpQ
  have hlogRatio : 0 ≤ Real.log (Real.exp 1 * (Q : ℝ) / Q1) :=
    Real.log_nonneg hratioOne
  have hcuberoot := vaughanCubeRoot_nonneg x
  have hfirst : 0 ≤ 4 * (x : ℝ) / Q1 := by positivity
  have hthird :
      0 ≤ 18 * vaughanCubeRoot x ^ 2 * Real.sqrt (Q : ℝ) := by
    positivity
  have hfourth :
      0 ≤ 5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
        Real.log (Real.exp 1 * (Q : ℝ) / Q1) := by
    positivity
  have hcoefficient :
      4 * Real.sqrt (x : ℝ) * (Q : ℝ) ≤
        vaughanPrimitiveMeanAbelEnvelope x Q1 Q := by
    unfold vaughanPrimitiveMeanAbelEnvelope
    linarith
  calc
    (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 ≤
        (Q : ℝ) * (4 * Real.log (x : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlogSq hQnonneg
    _ ≤ (Q : ℝ) *
        (4 * (Real.sqrt (x : ℝ) *
          vaughanProgressionMeanLogPower x)) := by
      gcongr
    _ = (4 * Real.sqrt (x : ℝ) * (Q : ℝ)) *
        vaughanProgressionMeanLogPower x := by ring
    _ ≤ vaughanPrimitiveMeanAbelEnvelope x Q1 Q *
        vaughanProgressionMeanLogPower x :=
      mul_le_mul_of_nonneg_right hcoefficient hL9nonneg

noncomputable def vaughanPrimitiveMeanCoefficient (A : ℝ) : ℝ :=
  max A (max (akbaryHambrookBilinearConstant / Real.log 2)
    (vaughanFourthBlockConstant A / Real.log 2))

noncomputable def vaughanPrimitiveMeanConstant (A : ℝ) : ℝ :=
  vaughanPrimitiveMeanCoefficient A *
    vaughanPrimitiveMeanHighLogCoefficient

theorem vaughanPrimitiveMeanCoefficient_nonneg (A : ℝ) :
    0 ≤ vaughanPrimitiveMeanCoefficient A := by
  have hc3 : 0 ≤ akbaryHambrookBilinearConstant / Real.log 2 := by
    positivity [akbaryHambrookBilinearConstant_pos]
  exact hc3.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem vaughanPrimitiveMeanConstant_nonneg (A : ℝ) :
    0 ≤ vaughanPrimitiveMeanConstant A := by
  unfold vaughanPrimitiveMeanConstant
  exact mul_nonneg (vaughanPrimitiveMeanCoefficient_nonneg A)
    vaughanPrimitiveMeanHighLogCoefficient_pos.le

theorem exists_vaughanPrimitiveMeanAbelEnvelope_mul_logPower_le_logSaving
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        ∀ Q : ℕ, siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
          (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
              Real.rpow (Real.log (x : ℝ)) (A + 5) →
            vaughanPrimitiveMeanAbelEnvelope x
                (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
                vaughanProgressionMeanLogPower x ≤
              40 * (x : ℝ) /
                Real.rpow (Real.log (x : ℝ)) A := by
  obtain ⟨Xthird, hXthird, hthirdGrowth⟩ :=
    exists_log_rpow_natCast_le_rpow (A + 5) (1 / 12) (by norm_num)
  obtain ⟨Xfourth, hXfourth, hfourthGrowth⟩ :=
    exists_log_rpow_natCast_le_rpow (A + 6) (1 / 6) (by norm_num)
  refine ⟨max Xthird Xfourth,
    hXthird.trans (le_max_left Xthird Xfourth), ?_⟩
  intro x hx Q hRQ hQrange
  have hxThird : Xthird ≤ x :=
    (le_max_left Xthird Xfourth).trans hx
  have hxFourth : Xfourth ≤ x :=
    (le_max_right Xthird Xfourth).trans hx
  have hx4 : 4 ≤ x := hXthird.trans hxThird
  have hxone : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlogOne
  have hApFive : 0 < A + 5 := by linarith
  have hscaleOne :
      1 ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.one_le_rpow hlogOne hApFive.le
  have hscalePos :
      0 < Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.rpow_pos_of_pos hlogPos _
  have hsavePos : 0 < Real.rpow (Real.log (x : ℝ)) A :=
    Real.rpow_pos_of_pos hlogPos _
  have hRone : 1 ≤ siegelWalfiszConductorCutoff (A + 5) x :=
    one_le_siegelWalfiszConductorCutoff hApFive hx4
  have hRoneReal :
      (1 : ℝ) ≤ (siegelWalfiszConductorCutoff (A + 5) x : ℝ) := by
    exact_mod_cast hRone
  have hRpos :
      (0 : ℝ) < (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    zero_lt_one.trans_le hRoneReal
  have hRQReal :
      (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hRQ
  have hQnonneg : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ) :=
    hQrange.trans (div_le_self (Real.sqrt_nonneg _) hscaleOne)
  have hlogPowerNonneg :=
    vaughanProgressionMeanLogPower_nonneg x
  have hlogPowerLe :=
    vaughanProgressionMeanLogPower_le_log_pow_five hx4
  have hscaleSplit :
      Real.rpow (Real.log (x : ℝ)) (A + 5) =
        Real.rpow (Real.log (x : ℝ)) A * Real.log (x : ℝ) ^ 5 := by
    simpa only [Real.rpow_eq_pow, Nat.cast_ofNat] using
      Real.rpow_add_natCast hlogPos.ne' A 5
  have hscaleSixSplit :
      Real.rpow (Real.log (x : ℝ)) (A + 6) =
        Real.rpow (Real.log (x : ℝ)) A * Real.log (x : ℝ) ^ 6 := by
    simpa only [Real.rpow_eq_pow, Nat.cast_ofNat] using
      Real.rpow_add_natCast hlogPos.ne' A 6
  have hfloor :
      Real.rpow (Real.log (x : ℝ)) (A + 5) / 2 <
        (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    Nat.div_two_lt_floor hscaleOne
  have hlogFifthDivFloor :
      Real.log (x : ℝ) ^ 5 /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤
        2 / Real.rpow (Real.log (x : ℝ)) A := by
    apply (div_le_div_iff₀ hRpos hsavePos).2
    rw [mul_comm, ← hscaleSplit]
    nlinarith
  have hfirst :
      (4 * (x : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ)) *
          vaughanProgressionMeanLogPower x ≤
        8 * ((x : ℝ) / Real.rpow (Real.log (x : ℝ)) A) := by
    have hp := mul_le_mul_of_nonneg_left hlogPowerLe
      (by positivity : 0 ≤ 4 * (x : ℝ) /
        (siegelWalfiszConductorCutoff (A + 5) x : ℝ))
    have hr := mul_le_mul_of_nonneg_left hlogFifthDivFloor
      (by positivity : 0 ≤ 4 * (x : ℝ))
    simp only [div_eq_mul_inv] at hp hr ⊢
    nlinarith only [hp, hr]
  have hQScale :
      (Q : ℝ) * Real.rpow (Real.log (x : ℝ)) (A + 5) ≤
        Real.sqrt (x : ℝ) :=
    (le_div_iff₀ hscalePos).1 hQrange
  have hQLogFifth :
      (Q : ℝ) * Real.log (x : ℝ) ^ 5 ≤
        Real.sqrt (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    simpa only [hscaleSplit, mul_comm, mul_left_comm, mul_assoc] using hQScale
  have hsecond :
      (4 * Real.sqrt (x : ℝ) * (Q : ℝ)) *
          vaughanProgressionMeanLogPower x ≤
        4 * ((x : ℝ) / Real.rpow (Real.log (x : ℝ)) A) := by
    have hp := mul_le_mul_of_nonneg_left hlogPowerLe
      (by positivity : 0 ≤ 4 * Real.sqrt (x : ℝ) * (Q : ℝ))
    have hq := mul_le_mul_of_nonneg_left hQLogFifth (Real.sqrt_nonneg (x : ℝ))
    rw [← mul_div_assoc, Real.mul_self_sqrt hxpos.le] at hq
    nlinarith only [hp, hq]
  have hthirdPower := hthirdGrowth x hxThird
  have hXElevenAdd :
      Real.rpow (x : ℝ) (11 / 12 : ℝ) *
          Real.rpow (x : ℝ) (1 / 12 : ℝ) = (x : ℝ) := by
    norm_num only [Real.rpow_eq_pow, ← Real.rpow_add hxpos, Real.rpow_one]
  have hthirdScale :
      Real.rpow (x : ℝ) (11 / 12 : ℝ) *
          Real.log (x : ℝ) ^ 5 ≤
        (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    have h := mul_le_mul_of_nonneg_left hthirdPower
      (show 0 ≤ Real.rpow (x : ℝ) (11 / 12 : ℝ) from
        Real.rpow_nonneg hxpos.le _)
    rw [hscaleSplit, hXElevenAdd] at h
    nlinarith only [h]
  have hthirdRoot :=
    vaughanCubeRoot_sq_mul_sqrt_le_rpow_eleven_twelfths hxone hQsqrt
  have hthird :
      (18 * vaughanCubeRoot x ^ 2 * Real.sqrt (Q : ℝ)) *
          vaughanProgressionMeanLogPower x ≤
        18 * ((x : ℝ) / Real.rpow (Real.log (x : ℝ)) A) := by
    have h := (mul_le_mul hthirdRoot hlogPowerLe hlogPowerNonneg
      (Real.rpow_nonneg hxpos.le _)).trans hthirdScale
    nlinarith only [h]
  have hQdivRone :
      (1 : ℝ) ≤ (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    (one_le_div hRpos).2 hRQReal
  have hargOne :
      (1 : ℝ) ≤ Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) := by
    simpa only [mul_div_assoc] using
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hQdivRone
  have hargPos :
      0 < Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) :=
    zero_lt_one.trans_le hargOne
  have hargLe :
      Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤
        Real.exp 1 * Real.sqrt (x : ℝ) :=
    (div_le_self
      (mul_nonneg (Real.exp_pos 1).le hQnonneg) hRoneReal).trans
      (mul_le_mul_of_nonneg_left hQsqrt (Real.exp_pos 1).le)
  have hlogRatio :
      Real.log (Real.exp 1 * (Q : ℝ) /
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ)) ≤
        (5 / 4 : ℝ) * Real.log (x : ℝ) := by
    exact (Real.log_le_log hargPos hargLe).trans
      (log_exp_mul_sqrt_lt_five_fourths_mul_log
        (show (4 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx4)).le
  have hfourthPower := hfourthGrowth x hxFourth
  have hXFiveAdd :
      Real.rpow (x : ℝ) (5 / 6 : ℝ) *
          Real.rpow (x : ℝ) (1 / 6 : ℝ) = (x : ℝ) := by
    norm_num only [Real.rpow_eq_pow, ← Real.rpow_add hxpos, Real.rpow_one]
  have hfourthScale :
      Real.rpow (x : ℝ) (5 / 6 : ℝ) *
          Real.log (x : ℝ) ^ 6 ≤
        (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    have h := mul_le_mul_of_nonneg_left hfourthPower
      (show 0 ≤ Real.rpow (x : ℝ) (5 / 6 : ℝ) from
        Real.rpow_nonneg hxpos.le _)
    rw [hscaleSixSplit, hXFiveAdd] at h
    nlinarith only [h]
  have hfourthRoot :=
    sqrt_mul_vaughanCubeRoot_eq_rpow_five_sixths hxone
  have hfourth :
      (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
          Real.log (Real.exp 1 * (Q : ℝ) /
            (siegelWalfiszConductorCutoff (A + 5) x : ℝ))) *
          vaughanProgressionMeanLogPower x ≤
        (25 / 4 : ℝ) * ((x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A) := by
    rw [hfourthRoot]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul hlogRatio hlogPowerLe hlogPowerNonneg (by positivity))
      (show 0 ≤ 5 * Real.rpow (x : ℝ) (5 / 6 : ℝ) from
        mul_nonneg (by norm_num) (Real.rpow_nonneg hxpos.le _))
    nlinarith only [h, hfourthScale]
  have htargetNonneg :
      0 ≤ (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A := by positivity
  unfold vaughanPrimitiveMeanAbelEnvelope
  simp only [div_eq_mul_inv] at hfirst hsecond hthird hfourth htargetNonneg ⊢
  nlinarith only [hfirst, hsecond, hthird, hfourth, htargetNonneg]

/-- Uniform estimates on the primitive character contributions below and above
the conductor cutoff. -/
structure OrdinaryConductorEstimates : Prop where
  small :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q R : ℕ,
              ((min R Q : ℕ) : ℝ) ≤ Real.log (x : ℝ) ^ D →
                smallConductorCenteredMass x Q R ≤
                  4 * (((min R Q - 1 : ℕ) : ℝ)) *
                    (1 + Real.log (Q : ℝ)) *
                      (C * ((x : ℝ) * Real.exp
                        (-c * Real.sqrt (Real.log (x : ℝ)))))
  large : ∀ (x Q R : ℕ) (_hx : 4 ≤ x)
    (_hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ))
    (_hR : 1 ≤ R) (_hRQ : R ≤ Q),
    largeConductorCenteredMass x Q R ≤
      (5 * vaughanPrimitiveMeanConstant
          (Real.log 4 + 4)) *
        vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
          vaughanProgressionMeanLogPower x

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_abelEnvelope_of_conductor_estimates (estimates : OrdinaryConductorEstimates) :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ, siegelWalfiszConductorCutoff D x ≤ Q →
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) →
                (∑ q ∈ Finset.Icc 1 Q,
                  maxCenteredProgressionDiscrepancyUpTo x q) ≤
                  (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
                    4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
                      (1 + Real.log (Q : ℝ)) *
                        (C * ((x : ℝ) * Real.exp
                          (-c * Real.sqrt (Real.log (x : ℝ))))) +
                    (5 * vaughanPrimitiveMeanConstant
                        (Real.log 4 + 4)) *
                      vaughanPrimitiveMeanAbelEnvelope x
                        (siegelWalfiszConductorCutoff D x : ℝ) Q *
                        vaughanProgressionMeanLogPower x := by
  intro D hD
  obtain ⟨C, c, hC, hc, X0, hX0, hsmall⟩ :=
    estimates.small D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro x hx Q hcutoffQ hQsqrt
  let R := siegelWalfiszConductorCutoff D x
  have hx4 : 4 ≤ x := hX0.trans hx
  have hR : 1 ≤ R := by
    simpa only [R] using one_le_siegelWalfiszConductorCutoff hD hx4
  have hRQ : R ≤ Q := by
    simpa only [R] using hcutoffQ
  have hmin : min R Q = R := min_eq_left hRQ
  have hcutoff :
      ((min R Q : ℕ) : ℝ) ≤ Real.log (x : ℝ) ^ D := by
    rw [hmin]
    simpa only [R] using natCast_siegelWalfiszConductorCutoff_le D x
  have hsmallBound := hsmall x hx Q R hcutoff
  have hlargeBound := estimates.large
    x Q R hx4 hQsqrt hR hRQ
  have hsplit :=
    sum_maxCenteredProgressionDiscrepancyUpTo_le_log_sq_add_small_add_large
      x Q R (by omega)
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          smallConductorCenteredMass x Q R +
            largeConductorCenteredMass x Q R := hsplit
    _ ≤ (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          4 * (((min R Q - 1 : ℕ) : ℝ)) *
            (1 + Real.log (Q : ℝ)) *
              (C * ((x : ℝ) * Real.exp
                (-c * Real.sqrt (Real.log (x : ℝ))))) +
          (5 * vaughanPrimitiveMeanConstant
              (Real.log 4 + 4)) *
            vaughanPrimitiveMeanAbelEnvelope x (R : ℝ) Q *
              vaughanProgressionMeanLogPower x :=
      add_le_add (add_le_add le_rfl hsmallBound) hlargeBound
    _ = _ := by simp only [hmin, R]

noncomputable def vaughanProgressionMeanConstant
    (A : ℝ) : ℝ :=
  1 + 5 * vaughanPrimitiveMeanConstant A

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_small_add_vaughanBound_of_conductor_estimates (estimates : OrdinaryConductorEstimates) :
    ∀ D : ℝ, 0 < D →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ, siegelWalfiszConductorCutoff D x ≤ Q →
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) →
                (∑ q ∈ Finset.Icc 1 Q,
                  maxCenteredProgressionDiscrepancyUpTo x q) ≤
                  4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
                    (1 + Real.log (Q : ℝ)) *
                      (C * ((x : ℝ) * Real.exp
                        (-c * Real.sqrt (Real.log (x : ℝ))))) +
                    vaughanProgressionMeanConstant
                        (Real.log 4 + 4) *
                      vaughanPrimitiveMeanAbelEnvelope x
                        (siegelWalfiszConductorCutoff D x : ℝ) Q *
                        vaughanProgressionMeanLogPower x := by
  intro D hD
  obtain ⟨C, c, hC, hc, X0, hX0, hcomposition⟩ :=
    (exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_abelEnvelope_of_conductor_estimates estimates)
      D hD
  refine ⟨C, c, hC, hc, X0, hX0, ?_⟩
  intro x hx Q hcutoffQ hQsqrt
  have hx4 : 4 ≤ x := hX0.trans hx
  have hcutoffOne : 1 ≤ siegelWalfiszConductorCutoff D x :=
    one_le_siegelWalfiszConductorCutoff hD hx4
  have hcutoffOneReal :
      (1 : ℝ) ≤ (siegelWalfiszConductorCutoff D x : ℝ) := by
    exact_mod_cast hcutoffOne
  have hcutoffQReal :
      (siegelWalfiszConductorCutoff D x : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hcutoffQ
  have hcorrection := vaughanPrimitiveMeanElementaryCorrection_le_abelEnvelope
    x Q (siegelWalfiszConductorCutoff D x : ℝ) hx4 hQsqrt
      hcutoffOneReal hcutoffQReal
  have hbase := hcomposition x hx Q hcutoffQ hQsqrt
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        (Q : ℝ) * Real.log ((Q * x : ℕ) : ℝ) ^ 2 +
          4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
            (1 + Real.log (Q : ℝ)) *
              (C * ((x : ℝ) * Real.exp
                (-c * Real.sqrt (Real.log (x : ℝ))))) +
          (5 * vaughanPrimitiveMeanConstant
              (Real.log 4 + 4)) *
            vaughanPrimitiveMeanAbelEnvelope x
              (siegelWalfiszConductorCutoff D x : ℝ) Q *
              vaughanProgressionMeanLogPower x := hbase
    _ ≤ vaughanPrimitiveMeanAbelEnvelope x
            (siegelWalfiszConductorCutoff D x : ℝ) Q *
            vaughanProgressionMeanLogPower x +
          4 * (((siegelWalfiszConductorCutoff D x - 1 : ℕ) : ℝ)) *
            (1 + Real.log (Q : ℝ)) *
              (C * ((x : ℝ) * Real.exp
                (-c * Real.sqrt (Real.log (x : ℝ))))) +
          (5 * vaughanPrimitiveMeanConstant
              (Real.log 4 + 4)) *
            vaughanPrimitiveMeanAbelEnvelope x
              (siegelWalfiszConductorCutoff D x : ℝ) Q *
              vaughanProgressionMeanLogPower x :=
      add_le_add (add_le_add hcorrection le_rfl) le_rfl
    _ = _ := by
      unfold vaughanProgressionMeanConstant
      ring

theorem exists_vaughanProgressionMeanAbelTerm_le_logSaving
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        ∀ Q : ℕ, siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
          (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
              Real.rpow (Real.log (x : ℝ)) (A + 5) →
            vaughanProgressionMeanConstant (Real.log 4 + 4) *
                vaughanPrimitiveMeanAbelEnvelope x
                  (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
                  vaughanProgressionMeanLogPower x ≤
              (40 * vaughanProgressionMeanConstant
                (Real.log 4 + 4)) * (x : ℝ) /
                  Real.rpow (Real.log (x : ℝ)) A := by
  obtain ⟨X0, hX0, hbound⟩ :=
    exists_vaughanPrimitiveMeanAbelEnvelope_mul_logPower_le_logSaving A hA
  refine ⟨X0, hX0, ?_⟩
  intro x hx Q hRQ hQrange
  have hbase := hbound x hx Q hRQ hQrange
  have hconstant :
      0 ≤ vaughanProgressionMeanConstant (Real.log 4 + 4) := by
    unfold vaughanProgressionMeanConstant
    have := vaughanPrimitiveMeanConstant_nonneg
      (Real.log 4 + 4)
    linarith
  calc
    vaughanProgressionMeanConstant (Real.log 4 + 4) *
          vaughanPrimitiveMeanAbelEnvelope x
            (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
          vaughanProgressionMeanLogPower x =
        vaughanProgressionMeanConstant (Real.log 4 + 4) *
          (vaughanPrimitiveMeanAbelEnvelope x
            (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
              vaughanProgressionMeanLogPower x) := by ring
    _ ≤ vaughanProgressionMeanConstant (Real.log 4 + 4) *
        (40 * (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A) :=
      mul_le_mul_of_nonneg_left hbase hconstant
    _ = (40 * vaughanProgressionMeanConstant
          (Real.log 4 + 4)) * (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) A := by ring

theorem exists_five_mul_sqrtLog_rpow_le_exp
    (A c : ℝ) (hc : 0 < c) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        5 * Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) ≤
          Real.exp (c * Real.sqrt (Real.log (x : ℝ))) := by
  have huTop : Tendsto
      (fun x : ℕ ↦ Real.sqrt (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdom :=
    (((isLittleO_rpow_exp_pos_mul_atTop (4 * A + 12) hc).const_mul_left 5).comp_tendsto
      huTop).eventuallyLE
  rw [Filter.eventually_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro x hx
  have hNx : N ≤ x := (le_max_right 4 N).trans hx
  have huNonneg : 0 ≤ Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_nonneg _
  have hleft :
      0 ≤ 5 * (Real.sqrt (Real.log (x : ℝ))) ^ (4 * A + 12) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg huNonneg _)
  have hbound := hN x hNx
  simp only [Function.comp_apply, Real.norm_eq_abs] at hbound
  rw [abs_of_nonneg hleft, abs_of_pos (Real.exp_pos _)] at hbound
  simpa only [Real.rpow_eq_pow] using hbound

theorem exists_siegelWalfiszSmallTerm_le_logSaving
    (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ C : ℝ, 0 ≤ C →
        ∀ x : ℕ, X0 ≤ x →
          ∀ Q : ℕ,
            siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) →
                4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
                    (1 + Real.log (Q : ℝ)) *
                      (C * ((x : ℝ) * Real.exp
                        (-c * Real.sqrt (Real.log (x : ℝ))))) ≤
                  C * (x : ℝ) /
                    Real.rpow (Real.log (x : ℝ)) A := by
  obtain ⟨X0, hX0, hpolynomial⟩ :=
    exists_five_mul_sqrtLog_rpow_le_exp A c hc
  refine ⟨X0, hX0, ?_⟩
  intro C hC x hx Q hRQ hQsqrt
  have hx4 : 4 ≤ x := hX0.trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlogOne
  have hlogNonneg : 0 ≤ Real.log (x : ℝ) := hlogPos.le
  have hApFive : 0 < A + 5 := by linarith
  have hRone : 1 ≤ siegelWalfiszConductorCutoff (A + 5) x :=
    one_le_siegelWalfiszConductorCutoff hApFive hx4
  have hQone : 1 ≤ Q := hRone.trans hRQ
  have hQpos : 0 < Q := Nat.zero_lt_of_lt hQone
  have hQoneReal : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQone
  have hRsubScale :
      (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) ≤
        Real.rpow (Real.log (x : ℝ)) (A + 5) := by
    calc
      (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) ≤
          (siegelWalfiszConductorCutoff (A + 5) x : ℝ) := by
        exact_mod_cast Nat.sub_le (siegelWalfiszConductorCutoff (A + 5) x) 1
      _ ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) :=
        natCast_siegelWalfiszConductorCutoff_le (A + 5) x
  have hfourLog :
      4 * (1 + Real.log (Q : ℝ)) ≤ 5 * Real.log (x : ℝ) :=
    (four_mul_one_add_log_lt_five_mul_log_of_le_sqrt hx4 hQpos hQsqrt).le
  have hfourLogNonneg : 0 ≤ 4 * (1 + Real.log (Q : ℝ)) := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQoneReal
    positivity
  have hprefix :
      4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) ≤
        5 * Real.rpow (Real.log (x : ℝ)) (A + 6) := by
    calc
      4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) =
        (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (4 * (1 + Real.log (Q : ℝ))) := by ring
      _ ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) *
          (5 * Real.log (x : ℝ)) :=
        mul_le_mul hRsubScale hfourLog hfourLogNonneg
          (Real.rpow_nonneg hlogNonneg _)
      _ = 5 * (Real.rpow (Real.log (x : ℝ)) (A + 5) *
          Real.log (x : ℝ)) := by ring
      _ = 5 * (Real.rpow (Real.log (x : ℝ)) (A + 5) *
          Real.rpow (Real.log (x : ℝ)) (1 : ℝ)) :=
        congrArg
          (fun y : ℝ => 5 *
            (Real.rpow (Real.log (x : ℝ)) (A + 5) * y))
          (Real.rpow_one (Real.log (x : ℝ))).symm
      _ = 5 * Real.rpow (Real.log (x : ℝ)) ((A + 5) + 1) :=
        congrArg (fun y : ℝ => 5 * y)
          (Real.rpow_add hlogPos (A + 5) 1).symm
      _ = 5 * Real.rpow (Real.log (x : ℝ)) (A + 6) := by ring_nf
  have hsqrtSq : Real.sqrt (Real.log (x : ℝ)) ^ 2 =
      Real.log (x : ℝ) := Real.sq_sqrt hlogNonneg
  have hpowerIdentity :
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
        Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) := by
    calc
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
          Real.rpow (Real.sqrt (Real.log (x : ℝ)) ^ 2) (2 * A + 6) := by
        rw [hsqrtSq]
      _ = Real.rpow
          (Real.rpow (Real.sqrt (Real.log (x : ℝ))) (2 : ℝ))
            (2 * A + 6) :=
        congrArg (fun y : ℝ => Real.rpow y (2 * A + 6))
          (Real.rpow_two (Real.sqrt (Real.log (x : ℝ)))).symm
      _ = Real.rpow (Real.sqrt (Real.log (x : ℝ)))
          ((2 : ℝ) * (2 * A + 6)) :=
        (Real.rpow_mul (Real.sqrt_nonneg _) 2 (2 * A + 6)).symm
      _ = Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) := by
        ring_nf
  have hpolynomialAtX := hpolynomial x hx
  have hdecay :
      5 * Real.rpow (Real.log (x : ℝ)) (2 * A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) ≤ 1 := by
    rw [hpowerIdentity]
    calc
      5 * Real.rpow (Real.sqrt (Real.log (x : ℝ))) (4 * A + 12) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) ≤
        Real.exp (c * Real.sqrt (Real.log (x : ℝ))) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) :=
        mul_le_mul_of_nonneg_right hpolynomialAtX (Real.exp_pos _).le
      _ = 1 := by
        rw [← Real.exp_add]
        convert Real.exp_zero using 1
        ring_nf
  have hscaleSplit :
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
        Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.rpow (Real.log (x : ℝ)) A := by
    calc
      Real.rpow (Real.log (x : ℝ)) (2 * A + 6) =
          Real.rpow (Real.log (x : ℝ)) ((A + 6) + A) := by ring_nf
      _ = Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.rpow (Real.log (x : ℝ)) A :=
        Real.rpow_add hlogPos (A + 6) A
  have hsavePos : 0 < Real.rpow (Real.log (x : ℝ)) A :=
    Real.rpow_pos_of_pos hlogPos _
  have hdecayDiv :
      5 * Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) ≤
        1 / Real.rpow (Real.log (x : ℝ)) A := by
    apply (le_div_iff₀ hsavePos).2
    calc
      5 * Real.rpow (Real.log (x : ℝ)) (A + 6) *
            Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) *
          Real.rpow (Real.log (x : ℝ)) A =
        5 * Real.rpow (Real.log (x : ℝ)) (2 * A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) := by
        rw [hscaleSplit]
        ring
      _ ≤ 1 := hdecay
  have htailNonneg :
      0 ≤ C * ((x : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log (x : ℝ)))) := by positivity
  calc
    4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) *
            (C * ((x : ℝ) * Real.exp
              (-c * Real.sqrt (Real.log (x : ℝ))))) ≤
        (5 * Real.rpow (Real.log (x : ℝ)) (A + 6)) *
          (C * ((x : ℝ) * Real.exp
            (-c * Real.sqrt (Real.log (x : ℝ))))) :=
      mul_le_mul_of_nonneg_right hprefix htailNonneg
    _ = (C * (x : ℝ)) *
        (5 * Real.rpow (Real.log (x : ℝ)) (A + 6) *
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ)))) := by ring
    _ ≤ (C * (x : ℝ)) *
        (1 / Real.rpow (Real.log (x : ℝ)) A) :=
      mul_le_mul_of_nonneg_left hdecayDiv (mul_nonneg hC hxpos.le)
    _ = C * (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) A := by ring

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_logSaving_of_conductor_estimates (estimates : OrdinaryConductorEstimates) :
    ∀ A : ℝ, 0 ≤ A →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ,
              siegelWalfiszConductorCutoff (A + 5) x ≤ Q →
                (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
                    Real.rpow (Real.log (x : ℝ)) (A + 5) →
                  (∑ q ∈ Finset.Icc 1 Q,
                    maxCenteredProgressionDiscrepancyUpTo x q) ≤
                    (C + 40 * vaughanProgressionMeanConstant
                      (Real.log 4 + 4)) * (x : ℝ) /
                        Real.rpow (Real.log (x : ℝ)) A := by
  intro A hA
  have hApFive : 0 < A + 5 := by linarith
  obtain ⟨C, c, hC, hc, Xbase, hXbase, hbase⟩ :=
    (exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_small_add_vaughanBound_of_conductor_estimates estimates)
      (A + 5) hApFive
  obtain ⟨Xsmall, hXsmall, hsmall⟩ :=
    exists_siegelWalfiszSmallTerm_le_logSaving A c hA hc
  obtain ⟨Xabel, hXabel, habel⟩ :=
    exists_vaughanProgressionMeanAbelTerm_le_logSaving A hA
  refine ⟨C, c, hC, hc, max Xbase (max Xsmall Xabel),
    hXbase.trans (le_max_left _ _), ?_⟩
  intro x hx Q hRQ hQrange
  have hxBase : Xbase ≤ x := (le_max_left Xbase (max Xsmall Xabel)).trans hx
  have hxPair : max Xsmall Xabel ≤ x :=
    (le_max_right Xbase (max Xsmall Xabel)).trans hx
  have hxSmall : Xsmall ≤ x := (le_max_left Xsmall Xabel).trans hxPair
  have hxAbel : Xabel ≤ x := (le_max_right Xsmall Xabel).trans hxPair
  have hx4 : 4 ≤ x := hXbase.trans hxBase
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hscaleOne :
      1 ≤ Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.one_le_rpow hlogOne hApFive.le
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ) :=
    hQrange.trans (div_le_self (Real.sqrt_nonneg _) hscaleOne)
  have hbaseAtX := hbase x hxBase Q hRQ hQsqrt
  have hsmallAtX := hsmall C hC.le x hxSmall Q hRQ hQsqrt
  have habelAtX := habel x hxAbel Q hRQ hQrange
  calc
    (∑ q ∈ Finset.Icc 1 Q,
        maxCenteredProgressionDiscrepancyUpTo x q) ≤
        4 * (((siegelWalfiszConductorCutoff (A + 5) x - 1 : ℕ) : ℝ)) *
          (1 + Real.log (Q : ℝ)) *
            (C * ((x : ℝ) * Real.exp
              (-c * Real.sqrt (Real.log (x : ℝ))))) +
          vaughanProgressionMeanConstant (Real.log 4 + 4) *
            vaughanPrimitiveMeanAbelEnvelope x
              (siegelWalfiszConductorCutoff (A + 5) x : ℝ) Q *
              vaughanProgressionMeanLogPower x := hbaseAtX
    _ ≤ C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A +
        (40 * vaughanProgressionMeanConstant
          (Real.log 4 + 4)) * (x : ℝ) /
            Real.rpow (Real.log (x : ℝ)) A :=
      add_le_add hsmallAtX habelAtX
    _ = (C + 40 * vaughanProgressionMeanConstant
          (Real.log 4 + 4)) * (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) A := by ring

theorem exists_siegelWalfiszConductorCutoff_le_logReducedSqrt
    (A : ℝ) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ x : ℕ, X0 ≤ x →
        (siegelWalfiszConductorCutoff (A + 5) x : ℝ) ≤
          Real.sqrt (x : ℝ) /
            Real.rpow (Real.log (x : ℝ)) (A + 5) := by
  have hdom :=
    ((isLittleO_log_rpow_rpow_atTop (2 * (A + 5))
      (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
        tendsto_natCast_atTop_atTop).eventuallyLE
  rw [Filter.eventually_atTop] at hdom
  obtain ⟨N, hN⟩ := hdom
  refine ⟨max 4 N, le_max_left _ _, ?_⟩
  intro x hx
  have hNx : N ≤ x := (le_max_right 4 N).trans hx
  have hx4 : 4 ≤ x := (le_max_left 4 N).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogOne : 1 ≤ Real.log (x : ℝ) := one_le_log_natCast hx4
  have hlogPos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlogOne
  have hscalePos :
      0 < Real.rpow (Real.log (x : ℝ)) (A + 5) :=
    Real.rpow_pos_of_pos hlogPos _
  have hgrowth := hN x hNx
  simp only [Function.comp_apply, Real.norm_eq_abs] at hgrowth
  rw [abs_of_nonneg (Real.rpow_nonneg hlogPos.le _),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hgrowth
  apply (le_div_iff₀ hscalePos).2
  calc
    (siegelWalfiszConductorCutoff (A + 5) x : ℝ) *
          Real.rpow (Real.log (x : ℝ)) (A + 5) ≤
        Real.rpow (Real.log (x : ℝ)) (A + 5) *
          Real.rpow (Real.log (x : ℝ)) (A + 5) :=
      mul_le_mul_of_nonneg_right
        (natCast_siegelWalfiszConductorCutoff_le (A + 5) x) hscalePos.le
    _ = Real.rpow (Real.log (x : ℝ)) ((A + 5) + (A + 5)) :=
      (Real.rpow_add hlogPos (A + 5) (A + 5)).symm
    _ = Real.rpow (Real.log (x : ℝ)) (2 * (A + 5)) := by ring_nf
    _ ≤ Real.rpow (x : ℝ) (1 / 2 : ℝ) := hgrowth
    _ = Real.sqrt (x : ℝ) := (Real.sqrt_eq_rpow (x : ℝ)).symm

theorem
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_logSaving_allCutoffs_of_conductor_estimates (estimates : OrdinaryConductorEstimates) :
    ∀ A : ℝ, 0 ≤ A →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∃ X0 : ℕ, 4 ≤ X0 ∧
          ∀ x : ℕ, X0 ≤ x →
            ∀ Q : ℕ,
              (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
                  Real.rpow (Real.log (x : ℝ)) (A + 5) →
                (∑ q ∈ Finset.Icc 1 Q,
                  maxCenteredProgressionDiscrepancyUpTo x q) ≤
                  (C + 40 * vaughanProgressionMeanConstant
                    (Real.log 4 + 4)) * (x : ℝ) /
                      Real.rpow (Real.log (x : ℝ)) A := by
  intro A hA
  obtain ⟨C, c, hC, hc, Xbase, hXbase, hbase⟩ :=
    (exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_logSaving_of_conductor_estimates estimates)
      A hA
  obtain ⟨Xrange, hXrange, hrange⟩ :=
    exists_siegelWalfiszConductorCutoff_le_logReducedSqrt A
  refine ⟨C, c, hC, hc, max Xbase Xrange,
    hXbase.trans (le_max_left _ _), ?_⟩
  intro x hx Q hQrange
  have hxBase : Xbase ≤ x := (le_max_left Xbase Xrange).trans hx
  have hxRange : Xrange ≤ x := (le_max_right Xbase Xrange).trans hx
  let R := siegelWalfiszConductorCutoff (A + 5) x
  have hRrange :
      (R : ℝ) ≤ Real.sqrt (x : ℝ) /
        Real.rpow (Real.log (x : ℝ)) (A + 5) := by
    simpa only [R] using hrange x hxRange
  by_cases hRQ : R ≤ Q
  · exact hbase x hxBase Q (by simpa only [R] using hRQ) hQrange
  · have hQR : Q ≤ R := (Nat.lt_of_not_ge hRQ).le
    calc
      (∑ q ∈ Finset.Icc 1 Q,
          maxCenteredProgressionDiscrepancyUpTo x q) ≤
          ∑ q ∈ Finset.Icc 1 R,
            maxCenteredProgressionDiscrepancyUpTo x q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc le_rfl hQR)
        intro q _ _
        exact maxCenteredProgressionDiscrepancyUpTo_nonneg x q
      _ ≤ (C + 40 * vaughanProgressionMeanConstant
            (Real.log 4 + 4)) * (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A :=
        hbase x hxBase R le_rfl hRrange

/-- The natural logarithmic powers and nonnegative constant required by
the translated 176 trial follow from the two primitive-conductor estimates. -/
theorem centered_bv_of_conductor_estimates (estimates : OrdinaryConductorEstimates)
    (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ (N : ℕ) in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^(j+5) →
      (∑ q ∈ Finset.Icc 1 Q, maxCenteredProgressionDiscrepancyUpTo N q) ≤
        D * N / (Real.log N)^j := by
  obtain ⟨C, c, _, _, X, hX, hbound⟩ :=
    exists_siegelWalfisz_sum_maxCenteredProgressionDiscrepancyUpTo_le_logSaving_allCutoffs_of_conductor_estimates
      estimates (j : ℝ) (Nat.cast_nonneg _)
  let D := C + 40 * vaughanProgressionMeanConstant (Real.log 4 + 4)
  refine ⟨max 0 D, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop X] with N hN Q hQ
  have E : (j:ℝ) + 5 = ((j+5 : ℕ) : ℝ) := by push_cast; rfl
  have hpow (m : ℕ) : Real.rpow (Real.log N) (m : ℝ) = (Real.log N)^m :=
    Real.rpow_natCast _ _
  have b := hbound N hN Q (by simpa only [E, hpow] using hQ)
  rw [hpow j] at b
  apply b.trans
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 0 D) (Nat.cast_nonneg N)) (pow_nonneg hlog _)

end PrimeGap186
