/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.DirichletPerronEstimates

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
open scoped Interval

noncomputable def twistVonMangoldt
    {q : ℕ} (chi : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => chi n) *
    fun n => (ArithmeticFunction.vonMangoldt n : ℂ)

theorem one_lt_perronAbscissa {x : ℝ} (hx : 1 < x) :
    1 < 1 + 1 / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have : 0 < 1 / Real.log x := by positivity
  linarith

theorem dirichletPerronStarredSum_twistVonMangoldt_eq
    {q x : ℕ} (chi : DirichletCharacter ℂ q) (hx : 0 < x) :
    twistedChebyshevSum x q chi =
      dirichletPerronStarredSum (twistVonMangoldt chi) x +
        (1 / 2 : ℂ) * twistVonMangoldt chi x := by
  rw [twistedChebyshevSum, dirichletPerronStarredSum]
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hx.ne')]
  simp only [twistVonMangoldt, Pi.mul_apply]
  ring

@[simp]
theorem dirichletPerronStarredSum_twistVonMangoldt_one
    {q : ℕ} (chi : DirichletCharacter ℂ q) :
    dirichletPerronStarredSum (twistVonMangoldt chi) 1 = 0 := by
  simp [dirichletPerronStarredSum, twistVonMangoldt,
    ArithmeticFunction.vonMangoldt_apply_one]

@[simp]
theorem dirichletPerronNearMass_twistVonMangoldt_one
    {q : ℕ} (chi : DirichletCharacter ℂ q) (U : ℝ) :
    dirichletPerronNearMass (twistVonMangoldt chi) 1 U = 0 := by
  calc
    _ = ∑' _ : ℕ, (0 : ℝ) := tsum_congr fun n => by
      rw [dirichletPerronNearError]
      split_ifs with h
      · norm_num at h
        have hn : n ≤ 1 := by exact_mod_cast h.2.2.1
        omega
      · simp
    _ = 0 := tsum_zero

theorem rpow_perronAbscissa_le_three_mul
    {x : ℝ} (hx : 1 < x) :
    x ^ (1 + 1 / Real.log x) ≤ 3 * x := by
  have hxPos : 0 < x := zero_lt_one.trans hx
  have hxNe : x ≠ 1 := hx.ne'
  rw [Real.rpow_add hxPos, Real.rpow_one, one_div,
    Real.rpow_inv_log hxPos hxNe]
  nlinarith [Real.exp_one_lt_three]

theorem norm_half_twistVonMangoldt_le_log
    {q x : ℕ} (chi : DirichletCharacter ℂ q) :
    ‖(1 / 2 : ℂ) * twistVonMangoldt chi x‖ ≤ Real.log x := by
  have hcoeff : ‖twistVonMangoldt chi x‖ ≤
      ArithmeticFunction.vonMangoldt x := by
    simp only [twistVonMangoldt, Pi.mul_apply, norm_mul]
    rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simpa using mul_le_mul_of_nonneg_right
      (chi.norm_le_one (x : ZMod q))
      ArithmeticFunction.vonMangoldt_nonneg
  calc
    ‖(1 / 2 : ℂ) * twistVonMangoldt chi x‖ =
        (1 / 2 : ℝ) * ‖twistVonMangoldt chi x‖ := by
      rw [norm_mul, norm_div, norm_one]
      norm_num
    _ ≤ ArithmeticFunction.vonMangoldt x := by
      have hv : 0 ≤ ArithmeticFunction.vonMangoldt x :=
        ArithmeticFunction.vonMangoldt_nonneg
      calc
        (1 / 2 : ℝ) * ‖twistVonMangoldt chi x‖ ≤
            (1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt x :=
          mul_le_mul_of_nonneg_left hcoeff (by norm_num)
        _ ≤ ArithmeticFunction.vonMangoldt x := by nlinarith
    _ ≤ Real.log x := ArithmeticFunction.vonMangoldt_le_log

theorem
    dirichletExplicitFormulaNormalizedRightEdge_eq_rawPerron_sub_baseOne
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U : ℝ} (hx : 1 < x) :
    dirichletExplicitFormulaNormalizedRightEdge chi x U =
      dirichletPerronIntegral
          ((fun n : ℕ => chi n) *
            fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          x (1 + 1 / Real.log x) U -
        dirichletPerronIntegral
          ((fun n : ℕ => chi n) *
            fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          1 (1 + 1 / Real.log x) U := by
  let alpha : ℝ := 1 + 1 / Real.log x
  let a : ℕ → ℂ := twistVonMangoldt chi
  have hxPos : 0 < x := zero_lt_one.trans hx
  have halphaOne : 1 < alpha := one_lt_perronAbscissa hx
  have halpha : 0 < alpha := zero_lt_one.trans halphaOne
  have hsum : LSeriesSummable a (alpha : ℂ) := by
    simpa [a, twistVonMangoldt] using
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi halphaOne
  have hpoint (t : ℝ) :
      dirichletExplicitFormulaIntegrand chi x
          ((alpha : ℂ) + t * I) =
        LSeries a ((alpha : ℂ) + t * I) *
            (x : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I) -
          LSeries a ((alpha : ℂ) + t * I) *
            (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I) := by
    let s : ℂ := (alpha : ℂ) + t * I
    have hsRe : s.re = alpha := by simp [s]
    have hs : 1 < s.re := by simpa [hsRe] using halphaOne
    have hsNe : s ≠ 0 := by
      intro hsZero
      have hre := congrArg Complex.re hsZero
      simp [s] at hre
      linarith
    have hlogDeriv :
        -logDeriv (DirichletCharacter.LFunction chi) s = LSeries a s := by
      rw [neg_logDeriv_LFunction_eq_LSeries chi hs,
        logDeriv_apply, ← neg_div,
        ← DirichletCharacter.LSeries_twist_vonMangoldt_eq chi hs]
      rfl
    rw [dirichletExplicitFormulaIntegrand, hlogDeriv,
      dirichletExplicitFormulaKernel_eq_cpow_sub_one_div hxPos hsNe]
    dsimp [a, s]
    simp only [one_cpow]
    ring
  have hxInt := intervalIntegrable_dirichletPerronLSeriesIntegrand
    (U := U) hsum hxPos halpha
  have hOneInt := intervalIntegrable_dirichletPerronLSeriesIntegrand
    (U := U) hsum (by norm_num : (0 : ℝ) < 1) halpha
  have hOneInt' : IntervalIntegrable
      (fun t : ℝ =>
        LSeries a ((alpha : ℂ) + t * I) *
          (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
            ((alpha : ℂ) + t * I)) volume (-U) U := by
    simpa using hOneInt
  have hintegral :
      (∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          ((alpha : ℂ) + t * I)) =
        (∫ t in -U..U,
          LSeries a ((alpha : ℂ) + t * I) *
            (x : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I)) -
        ∫ t in -U..U,
          LSeries a ((alpha : ℂ) + t * I) *
            (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
              ((alpha : ℂ) + t * I) := by
    rw [← intervalIntegral.integral_sub hxInt hOneInt']
    exact intervalIntegral.integral_congr fun t _ => hpoint t
  rw [dirichletExplicitFormulaNormalizedRightEdge,
    dirichletPerronIntegral, dirichletPerronIntegral]
  change (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        (∫ t in -U..U,
          dirichletExplicitFormulaIntegrand chi x
            ((alpha : ℂ) + t * I)) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (∫ t in -U..U,
            LSeries a ((alpha : ℂ) + t * I) *
              (x : ℂ) ^ ((alpha : ℂ) + t * I) /
                ((alpha : ℂ) + t * I)) -
        (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (∫ t in -U..U,
            LSeries a ((alpha : ℂ) + t * I) *
              (1 : ℂ) ^ ((alpha : ℂ) + t * I) /
                ((alpha : ℂ) + t * I))
  rw [hintegral]
  ring

theorem
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le_raw :
    ∃ P : ℕ, 1 ≤ P ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q)
        (x : ℕ) (U : ℝ),
          4 ≤ x → 2 ≤ U →
            ‖twistedChebyshevSum x q chi -
              dirichletExplicitFormulaNormalizedRightEdge chi x U‖ ≤
              P * ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) := by
  rcases exists_nat_dirichletPerronCoefficientMass_twist_vonMangoldt_le with
    ⟨B, hB, hmass⟩
  let P : ℕ := 128 * (B + 1)
  refine ⟨P, by dsimp [P]; omega, ?_⟩
  intro q _ chi x U hx hU
  let a : ℕ → ℂ := twistVonMangoldt chi
  let alpha : ℝ := 1 + 1 / Real.log x
  let A : ℝ := (x : ℝ) * Real.log x ^ 2 / U
  let L : ℝ := Real.log x
  have hxPos : 0 < x := by omega
  have hxReal : (0 : ℝ) < x := by exact_mod_cast hxPos
  have hxOne : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogOne : (1 : ℝ) ≤ L := by
    dsimp [L]
    have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    calc
      (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ = Real.log 4 := Real.log_four_eq.symm
      _ ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogPos : 0 < L := zero_lt_one.trans_le hlogOne
  have halphaOne : 1 < alpha := by
    dsimp [alpha, L] at *
    have : 0 < 1 / Real.log x := by positivity
    linarith
  have halpha : 0 < alpha := zero_lt_one.trans halphaOne
  have halphaTwo : alpha ≤ 2 := by
    dsimp [alpha, L] at *
    have hinv : 1 / Real.log x ≤ 1 :=
      (div_le_one hlogPos).2 hlogOne
    linarith
  have hUPos : 0 < U := zero_lt_two.trans_le hU
  have hsum : LSeriesSummable a (alpha : ℂ) := by
    simpa [a, twistVonMangoldt] using
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi halphaOne
  have hmassBound : dirichletPerronCoefficientMass a alpha ≤ B * L := by
    simpa [a, alpha, L, twistVonMangoldt] using hmass chi hx
  have hmassNonneg : 0 ≤ dirichletPerronCoefficientMass a alpha :=
    tsum_nonneg fun _ => norm_nonneg _
  have hnearBound : dirichletPerronNearMass a x U ≤ 32 * A := by
    have hnear :=
      dirichletPerronNearMass_twist_vonMangoldt_le chi hx hUPos
    change dirichletPerronNearMass a x U ≤ 32 * A
    calc
      dirichletPerronNearMass a x U ≤
          32 * (x : ℝ) * Real.log x ^ 2 / U := by
        simpa [a, twistVonMangoldt] using hnear
      _ = 32 * A := by dsimp [A]; ring
  have hxPerron := norm_dirichletPerronStarredSum_sub_integral_le
    hsum hxPos halpha halphaTwo hUPos
  have hxPow : (x : ℝ) ^ alpha ≤ 3 * x := by
    simpa [alpha] using rpow_perronAbscissa_le_three_mul hxOne
  have hfactor : 32 * (x : ℝ) ^ alpha / U ≤ 96 * x / U := by
    exact div_le_div_of_nonneg_right
      (by nlinarith [hxPow]) hUPos.le
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hmassTerm :
      (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha ≤
        96 * B * A := by
    calc
      (32 * (x : ℝ) ^ alpha / U) *
          dirichletPerronCoefficientMass a alpha ≤
          (96 * (x : ℝ) / U) * (B * L) :=
        mul_le_mul hfactor hmassBound hmassNonneg (by positivity)
      _ = 96 * B * ((x : ℝ) * L / U) := by ring
      _ ≤ 96 * B * ((x : ℝ) * L ^ 2 / U) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLsq hxReal.le) hUPos.le
      _ = 96 * B * A := by rfl
  have hxError :
      ‖dirichletPerronStarredSum a x -
          dirichletPerronIntegral a x alpha U‖ ≤
        (32 + 96 * B) * A := by
    exact hxPerron.trans <| calc
      dirichletPerronNearMass a x U +
          (32 * (x : ℝ) ^ alpha / U) *
            dirichletPerronCoefficientMass a alpha ≤
          32 * A + 96 * B * A := add_le_add hnearBound hmassTerm
      _ = (32 + 96 * B) * A := by ring
  have hbasePerron := norm_dirichletPerronStarredSum_sub_integral_le
    (x := 1) hsum one_pos halpha halphaTwo hUPos
  have hbaseError :
      ‖dirichletPerronIntegral a 1 alpha U‖ ≤ 16 * B * L := by
    have hfactorOne : (32 : ℝ) / U ≤ 16 := by
      rw [div_le_iff₀ hUPos]
      nlinarith
    have hraw :
        ‖dirichletPerronIntegral a 1 alpha U‖ ≤
          (32 / U) * dirichletPerronCoefficientMass a alpha := by
      simpa [a, Real.one_rpow] using hbasePerron
    exact hraw.trans <| calc
      (32 / U) * dirichletPerronCoefficientMass a alpha ≤
          16 * (B * L) :=
        mul_le_mul hfactorOne hmassBound hmassNonneg (by norm_num)
      _ = 16 * B * L := by ring
  have hstar := dirichletPerronStarredSum_twistVonMangoldt_eq chi hxPos
  have hright :=
    dirichletExplicitFormulaNormalizedRightEdge_eq_rawPerron_sub_baseOne
      (U := U) chi hxOne
  have hendpoint := norm_half_twistVonMangoldt_le_log (x := x) chi
  have hdecomp :
      twistedChebyshevSum x q chi -
          dirichletExplicitFormulaNormalizedRightEdge chi x U =
        (1 / 2 : ℂ) * a x +
          (dirichletPerronStarredSum a x -
            dirichletPerronIntegral a x alpha U) +
          dirichletPerronIntegral a 1 alpha U := by
    rw [hright, hstar]
    dsimp [a, alpha, twistVonMangoldt]
    ring
  have hA : 0 ≤ A := by dsimp [A, L]; positivity
  have hcoeffA : (32 : ℝ) + 96 * B ≤ P := by
    dsimp [P]
    push_cast
    nlinarith [show (1 : ℝ) ≤ B by exact_mod_cast hB]
  have hcoeffL : (1 : ℝ) + 16 * B ≤ P := by
    dsimp [P]
    push_cast
    nlinarith [show (1 : ℝ) ≤ B by exact_mod_cast hB]
  rw [hdecomp]
  calc
    ‖(1 / 2 : ℂ) * a x +
        (dirichletPerronStarredSum a x -
          dirichletPerronIntegral a x alpha U) +
        dirichletPerronIntegral a 1 alpha U‖ ≤
      ‖(1 / 2 : ℂ) * a x‖ +
        ‖dirichletPerronStarredSum a x -
          dirichletPerronIntegral a x alpha U‖ +
        ‖dirichletPerronIntegral a 1 alpha U‖ :=
      (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ L + (32 + 96 * B) * A + 16 * B * L :=
      add_le_add (add_le_add (by simpa [a, L] using hendpoint) hxError)
        hbaseError
    _ = (32 + 96 * B) * A + (1 + 16 * B) * L := by ring
    _ ≤ P * A + P * L :=
      add_le_add (mul_le_mul_of_nonneg_right hcoeffA hA)
        (mul_le_mul_of_nonneg_right hcoeffL hlogPos.le)
    _ = (P : ℝ) *
        ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) := by
      dsimp [A, L]
      ring

theorem
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le :
    ∃ P : ℕ, 1 ≤ P ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q)
        (x : ℕ) (T U : ℝ),
          4 ≤ x → 2 ≤ T → T ≤ x → U ∈ Set.Icc T (T + 1) →
            ‖twistedChebyshevSum x q chi -
              dirichletExplicitFormulaNormalizedRightEdge chi x U‖ ≤
              P * dirichletExplicitFormulaErrorScale x q T := by
  rcases
      exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le_raw
    with ⟨P, hP, hraw⟩
  refine ⟨2 * P, by omega, ?_⟩
  intro q _ chi x T U hx hT hTx hU
  have hUtwo : 2 ≤ U := hT.trans hU.1
  have hrawBound := hraw q chi x U hx hUtwo
  have hxPos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hTPos : 0 < T := zero_lt_two.trans_le hT
  have hUPos : 0 < U := hTPos.trans_le hU.1
  have hqOne : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hxProduct : (x : ℝ) ≤ (x : ℝ) * q := by
    simpa using mul_le_mul_of_nonneg_left hqOne hxPos.le
  have hlog : Real.log x ≤ Real.log ((x : ℝ) * q) :=
    Real.log_le_log hxPos hxProduct
  have hlogOne : (1 : ℝ) ≤ Real.log x := by
    have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
      (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
        Real.log_two_gt_d9
    calc
      (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ = Real.log 4 := Real.log_four_eq.symm
      _ ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogProductOne :
      (1 : ℝ) ≤ Real.log ((x : ℝ) * q) := hlogOne.trans hlog
  have hlogSq : Real.log x ^ 2 ≤
      Real.log ((x : ℝ) * q) ^ 2 := by
    nlinarith
  let E : ℝ := dirichletExplicitFormulaErrorScale x q T
  have hE : 0 ≤ E := by
    dsimp [E, dirichletExplicitFormulaErrorScale]
    positivity
  have hreciprocal :
      (x : ℝ) * Real.log x ^ 2 / U ≤ E := by
    calc
      (x : ℝ) * Real.log x ^ 2 / U ≤
          (x : ℝ) * Real.log x ^ 2 / T :=
        div_le_div_of_nonneg_left (by positivity) hTPos hU.1
      _ ≤ (x : ℝ) * Real.log ((x : ℝ) * q) ^ 2 / T :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogSq hxPos.le) hTPos.le
      _ = E := by rfl
  have hstandalone : Real.log x ≤ E := by
    have hxT : (1 : ℝ) ≤ (x : ℝ) / T :=
      (le_div_iff₀ hTPos).2 (by simpa using hTx)
    have hlogLeSquare : Real.log x ≤
        Real.log ((x : ℝ) * q) ^ 2 := by
      nlinarith
    calc
      Real.log x ≤ Real.log ((x : ℝ) * q) ^ 2 := hlogLeSquare
      _ = 1 * Real.log ((x : ℝ) * q) ^ 2 := by ring
      _ ≤ ((x : ℝ) / T) *
          Real.log ((x : ℝ) * q) ^ 2 :=
        mul_le_mul_of_nonneg_right hxT (sq_nonneg _)
      _ = E := by
        dsimp [E, dirichletExplicitFormulaErrorScale]
        ring
  exact hrawBound.trans <| calc
    (P : ℝ) *
        ((x : ℝ) * Real.log x ^ 2 / U + Real.log x) ≤
        (P : ℝ) * (E + E) :=
      mul_le_mul_of_nonneg_left (add_le_add hreciprocal hstandalone)
        (by positivity)
    _ = ((2 * P : ℕ) : ℝ) * E := by
      push_cast
      ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem
  exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le_of_isPrimitive :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi.IsPrimitive →
          ∀ T : ℝ, 2 ≤ T →
            ∀ x : ℕ, 4 ≤ x → T ≤ (x : ℝ) →
              ‖twistedChebyshevSum x q chi -
                  dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
                (K : ℝ) *
                  dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
  obtain ⟨A, hA, C, hC, hcontour⟩ :=
    exists_nat_norm_dirichletExplicitFormulaNormalizedRightEdge_sub_mainZeroTerms_le
  obtain ⟨P, hP, hperron⟩ :=
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaNormalizedRightEdge_le
  let K : ℕ := P + 1700 * A * C
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  intro q _ chi hchi T hT
  obtain ⟨U, hU, _, hcontourU⟩ := hcontour q chi hchi T hT
  intro x hx hTx
  have hperronU := hperron q chi x T U hx hT hTx hU
  have hcontourX := hcontourU (x : ℝ) hTx
  let E : ℝ := dirichletExplicitFormulaErrorScale (x : ℝ) q T
  calc
    ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ =
        ‖(twistedChebyshevSum x q chi -
            dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U) +
          (dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T)‖ := by
      congr 1
      ring
    _ ≤ ‖twistedChebyshevSum x q chi -
            dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U‖ +
          ‖dirichletExplicitFormulaNormalizedRightEdge chi (x : ℝ) U -
            dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ :=
      norm_add_le _ _
    _ ≤ (P : ℝ) * E + 1700 * (A : ℝ) * C * E :=
      add_le_add hperronU hcontourX
    _ = (K : ℝ) *
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
      dsimp [K, E]
      push_cast
      ring

theorem norm_dirichletExplicitFormulaKernel_le_rpow_mul_log
    {x : ℝ} (hx : 1 ≤ x) {rho : ℂ} (hrho : 0 ≤ rho.re) :
    ‖dirichletExplicitFormulaKernel x rho‖ ≤
      x ^ rho.re * Real.log x := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  by_cases hrhozero : rho = 0
  · subst rho
    simp [dirichletExplicitFormulaKernel_zero, abs_of_nonneg hlog]
  let L : ℂ := (Real.log x : ℂ)
  let f : ℂ → ℂ := fun z => NormedSpace.exp (z • L)
  let C : ℝ := x ^ rho.re * Real.log x
  have hderiv : ∀ z ∈ segment ℝ (0 : ℂ) rho,
      HasDerivWithinAt f (NormedSpace.exp (z • L) * L)
        (segment ℝ (0 : ℂ) rho) z := by
    intro z hz
    exact (hasDerivAt_exp_smul_const L z).hasDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ (0 : ℂ) rho,
      ‖NormedSpace.exp (z • L) * L‖ ≤ C := by
    intro z hz
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hbOne : b ≤ 1 := by linarith
    have hre : (a • (0 : ℂ) + b • rho).re ≤ rho.re := by
      simp only [smul_zero, zero_add, Complex.smul_re, smul_eq_mul]
      nlinarith
    have hre' : (0 + (b : ℂ) * rho).re ≤ rho.re := by
      simpa [smul_eq_mul] using hre
    have hexp :
        ‖NormedSpace.exp ((a • (0 : ℂ) + b • rho) • L)‖ ≤
          x ^ rho.re := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
      rw [Real.rpow_def_of_pos hxpos]
      apply Real.exp_le_exp.mpr
      dsimp [L]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      calc
        (0 + (b : ℂ) * rho).re * Real.log x ≤
            rho.re * Real.log x :=
          mul_le_mul_of_nonneg_right hre' hlog
        _ = Real.log x * rho.re := mul_comm _ _
    rw [norm_mul]
    have hnormL : ‖L‖ = Real.log x := by
      simp [L, abs_of_nonneg hlog]
    rw [hnormL]
    exact mul_le_mul_of_nonneg_right hexp hlog
  have hmv :=
    (convex_segment (0 : ℂ) rho).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound
      (left_mem_segment ℝ (0 : ℂ) rho)
      (right_mem_segment ℝ (0 : ℂ) rho)
  have hmul := mul_dirichletExplicitFormulaKernel x rho
  have hnormrho : 0 < ‖rho‖ := norm_pos_iff.mpr hrhozero
  have hnum :
      ‖Complex.exp (rho * (Real.log x : ℂ)) - 1‖ ≤ C * ‖rho‖ := by
    simpa [f, L, C, Complex.exp_eq_exp_ℂ, smul_eq_mul] using hmv
  calc
    ‖dirichletExplicitFormulaKernel x rho‖ =
        ‖Complex.exp (rho * (Real.log x : ℂ)) - 1‖ / ‖rho‖ := by
      rw [← hmul, norm_mul, mul_div_cancel_left₀ _ hnormrho.ne']
    _ ≤ (C * ‖rho‖) / ‖rho‖ :=
      div_le_div_of_nonneg_right hnum hnormrho.le
    _ = x ^ rho.re * Real.log x := by
      rw [mul_div_cancel_right₀ C hnormrho.ne']

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

theorem dirichletExplicitFormulaMainZeroTerms_eq_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    dirichletExplicitFormulaMainZeroTerms chi x T =
      dirichletExplicitFormulaMainZeroTerms
        chi.primitiveCharacter x T := by
  classical
  have hprincipal : chi = 1 ↔ chi.primitiveCharacter = 1 := by
    constructor
    · intro hchi
      subst chi
      exact DirichletCharacter.primitiveCharacter_one
    · intro hprimitive
      rw [← chi.changeLevel_primitiveCharacter]
      exact (DirichletCharacter.changeLevel_eq_one_iff
        chi.conductor_dvd_level).2 hprimitive
  rw [dirichletExplicitFormulaMainZeroTerms,
    dirichletExplicitFormulaMainZeroTerms,
    dirichletNontrivialZeroKernelSum_eq_inducingPrimitive chi x T]
  congr 1
  by_cases hchi : chi = 1
  · rw [if_pos hchi, if_pos (hprincipal.mp hchi)]
  · rw [if_neg hchi, if_neg (mt hprincipal.mpr hchi)]

theorem
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q),
          ∀ T : ℝ, 2 ≤ T →
            ∀ x : ℕ, 4 ≤ x → T ≤ (x : ℝ) →
              ‖twistedChebyshevSum x q chi -
                  dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ ≤
                (K : ℝ) *
                  dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
  obtain ⟨P, hP, hprimitive⟩ :=
    exists_nat_norm_twistedChebyshevSum_sub_dirichletExplicitFormulaMainZeroTerms_le_of_isPrimitive
  let K : ℕ := P + 1
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  intro q _ chi T hT x hx hTx
  have hTpos : 0 < T := zero_lt_two.trans_le hT
  have hxposNat : 0 < x := by omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hxposNat
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hqoneNat : 1 ≤ q := NeZero.pos q
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hqoneNat
  have hdposNat : 0 < chi.conductor :=
    Nat.pos_of_ne_zero chi.conductor_ne_zero
  have hdone : (1 : ℝ) ≤ chi.conductor := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr chi.conductor_ne_zero)
  have hdqNat : chi.conductor ≤ q :=
    Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  have hdq : (chi.conductor : ℝ) ≤ q := by exact_mod_cast hdqNat
  have hproduct :
      (x : ℝ) * chi.conductor ≤ (x : ℝ) * q :=
    mul_le_mul_of_nonneg_left hdq hxpos.le
  have hlogProduct :
      Real.log ((x : ℝ) * chi.conductor) ≤
        Real.log ((x : ℝ) * q) :=
    Real.log_le_log
      (mul_pos hxpos (by exact_mod_cast hdposNat)) hproduct
  have hlogConductor :
      0 ≤ Real.log ((x : ℝ) * chi.conductor) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hxone hdone)
  have hlogLevel : 0 ≤ Real.log ((x : ℝ) * q) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hxone hqone)
  have hlogSquare :
      Real.log ((x : ℝ) * chi.conductor) ^ 2 ≤
        Real.log ((x : ℝ) * q) ^ 2 :=
    (sq_le_sq₀ hlogConductor hlogLevel).2 hlogProduct
  have hscale :
      dirichletExplicitFormulaErrorScale (x : ℝ) chi.conductor T ≤
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
    rw [dirichletExplicitFormulaErrorScale,
      dirichletExplicitFormulaErrorScale]
    apply (div_le_div_iff_of_pos_right hTpos).2
    exact mul_le_mul_of_nonneg_left hlogSquare hxpos.le
  have hxdiv : (1 : ℝ) ≤ (x : ℝ) / T :=
    (le_div_iff₀ hTpos).2 (by simpa using hTx)
  have hcorrectionScale :
      Real.log ((q * x : ℕ) : ℝ) ^ 2 ≤
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
    calc
      Real.log ((q * x : ℕ) : ℝ) ^ 2 =
          Real.log ((x : ℝ) * q) ^ 2 := by
        rw [Nat.cast_mul, mul_comm]
      _ ≤ Real.log ((x : ℝ) * q) ^ 2 * ((x : ℝ) / T) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hxdiv
            (sq_nonneg (Real.log ((x : ℝ) * q)))
      _ = dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
        rw [dirichletExplicitFormulaErrorScale]
        ring
  have hcorrection :
      ‖twistedChebyshevSum x q chi -
          twistedChebyshevSum x chi.conductor chi.primitiveCharacter‖ ≤
        Real.log ((q * x : ℕ) : ℝ) ^ 2 := by
    simpa only [norm_sub_rev] using
      norm_primitiveTwistedChebyshevSum_sub_le_log_mul_sq
        (x := x) chi (by omega) hqoneNat
  have hprimitiveBound :=
    hprimitive chi.conductor chi.primitiveCharacter
      chi.primitiveCharacter_isPrimitive T hT x hx hTx
  have hmain :=
    dirichletExplicitFormulaMainZeroTerms_eq_inducingPrimitive
      chi (x : ℝ) T
  calc
    ‖twistedChebyshevSum x q chi -
          dirichletExplicitFormulaMainZeroTerms chi (x : ℝ) T‖ =
        ‖(twistedChebyshevSum x q chi -
            twistedChebyshevSum x chi.conductor chi.primitiveCharacter) +
          (twistedChebyshevSum x chi.conductor chi.primitiveCharacter -
            dirichletExplicitFormulaMainZeroTerms
              chi.primitiveCharacter (x : ℝ) T)‖ := by
      rw [hmain]
      congr 1
      ring
    _ ≤ ‖twistedChebyshevSum x q chi -
            twistedChebyshevSum x chi.conductor chi.primitiveCharacter‖ +
          ‖twistedChebyshevSum x chi.conductor chi.primitiveCharacter -
            dirichletExplicitFormulaMainZeroTerms
              chi.primitiveCharacter (x : ℝ) T‖ :=
      norm_add_le _ _
    _ ≤ Real.log ((q * x : ℕ) : ℝ) ^ 2 +
          (P : ℝ) *
            dirichletExplicitFormulaErrorScale
              (x : ℝ) chi.conductor T :=
      add_le_add hcorrection hprimitiveBound
    _ ≤ dirichletExplicitFormulaErrorScale (x : ℝ) q T +
          (P : ℝ) * dirichletExplicitFormulaErrorScale (x : ℝ) q T :=
      add_le_add hcorrectionScale
        (mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg P))
    _ = (K : ℝ) *
        dirichletExplicitFormulaErrorScale (x : ℝ) q T := by
      dsimp [K]
      push_cast
      ring

theorem exists_nat_nonprincipalNontrivialLFunctionZero_re_lt_of_sq_ne_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 ≠ 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              rho.re <
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho.im| + 2))) := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℝ := max 2
    (max (1 / Real.log 2) (4 + 6 * K + 3 * C / Real.log 2))
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let m : ℝ := M
  have hMtwoReal : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2
      (max (1 / Real.log 2)
        (4 + 6 * K + 3 * C / Real.log 2))).trans_lt (by simpa [B] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by
      simpa [m] using hMtwoReal.le
    exact_mod_cast hcast
  have hMinvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    have hle :
        1 / Real.log 2 ≤ B :=
      (le_max_left (1 / Real.log 2)
        (4 + 6 * K + 3 * C / Real.log 2)).trans
          (le_max_right 2 _)
    exact hle.trans_lt hM
  have hMthreshold :
      4 + 6 * K + 3 * C / Real.log 2 < m := by
    dsimp [m]
    have hle :
        4 + 6 * K + 3 * C / Real.log 2 ≤ B :=
      (le_max_right (1 / Real.log 2)
        (4 + 6 * K + 3 * C / Real.log 2)).trans
          (le_max_right 2 _)
    exact hle.trans_lt hM
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by
        field_simp
      _ < m * Real.log 2 :=
        mul_lt_mul_of_pos_right hMinvLog hlogTwo
  have hcoefficient :
      3 * C / Real.log 2 < m - 4 - 6 * K := by
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho
  let Q : ℝ := (q : ℝ) * (|rho.im| + 2)
  let L : ℝ := Real.log Q
  let sigma : ℝ := 1 + 1 / (m * L)
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have hsigma_one : 1 < sigma := by
    dsimp [sigma]
    have : 0 < 1 / (m * L) := one_div_pos.mpr hmLpos
    linarith
  have hsigma_two : sigma < 2 := by
    dsimp [sigma]
    have hinv : (m * L)⁻¹ < 1 := (inv_lt_one₀ hmLpos).2 hmLone
    rw [one_div]
    linarith
  obtain ⟨hchi, hzero, hrho_pos, hrho_one⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  by_contra hcontra
  have hbeta : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
    simpa [m, L, Q] using le_of_not_gt hcontra
  have hreciprocal :
      (m - 1) * L ≤ (sigma - rho.re)⁻¹ := by
    simpa [sigma] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho.re) hMtwoReal.le hLpos hbeta hrho_one
  let Z : ℂ →₀ ℕ := Finsupp.single rho 1
  have hZsupport :
      ∀ z ∈ Z.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single rho one_ne_zero] at hz
    simp only [Finset.mem_singleton] at hz
    subst z
    exact ⟨hrho, by simp⟩
  have horder :
      1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction chi) rho := by
    have hdiv := one_le_divisor_LFunction_of_zero
      (U := Set.univ) (s := rho) hchi (Set.mem_univ rho) hzero
    rw [divisor_LFunction_apply_eq_analyticOrderNatAt
      hchi (Set.mem_univ rho)] at hdiv
    exact_mod_cast hdiv
  have hZmult :
      ∀ z : ℂ,
        Z z ≤ analyticOrderNatAt (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz : z = rho
    · subst z
      simpa [Z] using horder
    · simp [Z, hz]
  have hchiRaw := hselected q chi hchi rho.im sigma Z
    hsigma_one.le hsigma_two.le hZsupport hZmult
  have hZsum :
      Z.sum (fun z n =>
          (n : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
        (sigma - rho.re)⁻¹ := by
    calc
      Z.sum (fun z n =>
          (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          ((1 : ℕ) : ℝ) *
            (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
        dsimp [Z]
        exact Finsupp.sum_single_index (a := rho) (b := 1)
          (h := fun (z : ℂ) (n : ℕ) =>
            (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
          (by norm_num)
      _ = (sigma - rho.re)⁻¹ := by
        rw [Nat.cast_one, one_mul, re_inv_same_height]
  change Z.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho.im * I)).re at hchiRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZsum, hresidual] at hchiRaw
  have hchiLower :
      (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re := by
    linarith
  have hsquareRaw := hselected q (chi ^ 2) hsquare (2 * rho.im) sigma 0
    hsigma_one.le hsigma_two.le (by simp) (by simp)
  rw [Finsupp.sum_zero_index] at hsquareRaw
  change 0 - (16 * (A : ℝ) + 3) *
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) / 3 ≤
    (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
      ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re at hsquareRaw
  have hsquareResidual :
      (16 * (A : ℝ) + 3) *
          Real.log ((q : ℝ) * (|2 * rho.im| + 2)) / 3 =
        K * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
    dsimp [K]
    ring
  rw [hsquareResidual, zero_sub] at hsquareRaw
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho.im
  have hsquareLower :
      -2 * K * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
          ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re := by
    have hmul := mul_le_mul_of_nonneg_left hdoubleLog hKpos.le
    nlinarith
  have hphase :=
    three_four_one_zeta_neg_logDeriv_LFunction_nonneg
      chi hsigma_one rho.im
  have hevalOne :
      (sigma : ℂ) + I * rho.im = (sigma : ℂ) + rho.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho.im : ℝ) =
        (sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I := by ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpole : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigma_one hsigma_two
  rw [hpole] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hphaseUpper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
          ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re ≤
        3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
    linarith only [hphase]
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
          ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re <
        3 * m * L + 3 * C := by
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hlower :
      (4 * m - 4 - 6 * K) * L ≤
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2))
            ((sigma : ℂ) + ((2 * rho.im : ℝ) : ℂ) * I)).re := by
    nlinarith
  have hcoefficient_pos : 0 < m - 4 - 6 * K :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hcoefficient
  have hcoefficientLog :
      3 * C < (m - 4 - 6 * K) * Real.log 2 := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by
        field_simp
      _ < (m - 4 - 6 * K) * Real.log 2 :=
        mul_lt_mul_of_pos_right hcoefficient hlogTwo
  have hscaleCoefficient :
      (m - 4 - 6 * K) * Real.log 2 ≤
        (m - 4 - 6 * K) * L :=
    mul_le_mul_of_nonneg_left hlogLower hcoefficient_pos.le
  have hcontradiction :
      3 * m * L + 3 * C < (4 * m - 4 - 6 * K) * L := by
    calc
      3 * m * L + 3 * C <
          3 * m * L + (m - 4 - 6 * K) * L :=
        add_lt_add_right (hcoefficientLog.trans_le hscaleCoefficient) _
      _ = (4 * m - 4 - 6 * K) * L := by ring
  exact (not_lt_of_ge (hlower.trans hupper.le)) hcontradiction

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
open scoped ComplexConjugate

theorem conj_LSeries_conj_eq_inv
    {q : ℕ} (chi : DirichletCharacter ℂ q) (s : ℂ) :
    conj (LSeries (chi ·) (conj s)) = LSeries (chi⁻¹ ·) s := by
  rw [LSeries, conj_tsum, LSeries]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
      map_div₀]
    have hcoeff : (starRingEnd ℂ) (chi n) = chi⁻¹ n := by
      change star (chi n) = chi⁻¹ n
      exact MulChar.star_apply' chi n
    rw [hcoeff]
    congr 1
    rw [← Complex.conj_cpow (n : ℂ) s (by
      rw [Complex.natCast_arg]
      exact ne_of_eq_of_ne rfl Real.pi_ne_zero.symm),
      Complex.conj_natCast]

theorem LFunction_inv_conj
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction chi⁻¹ (conj s) =
      conj (DirichletCharacter.LFunction chi s) := by
  have hinvAnalytic : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunction chi⁻¹) Set.univ :=
    DifferentiableOn.analyticOnNhd
      (DirichletCharacter.differentiable_LFunction
        (inv_ne_one.mpr hchi)).differentiableOn isOpen_univ
  have hconjAnalytic : AnalyticOnNhd ℂ
      (fun z : ℂ =>
        conj (DirichletCharacter.LFunction chi (conj z))) Set.univ :=
    DifferentiableOn.analyticOnNhd (fun z _ =>
      (differentiableAt_conj_conj_iff.mpr
        (DirichletCharacter.differentiable_LFunction hchi (conj z))).differentiableWithinAt)
      isOpen_univ
  have heq (z : ℂ) (hz : 1 < z.re) :
      DirichletCharacter.LFunction chi⁻¹ z =
        conj (DirichletCharacter.LFunction chi (conj z)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries chi⁻¹ hz,
      DirichletCharacter.LFunction_eq_LSeries chi (by simpa using hz)]
    exact (conj_LSeries_conj_eq_inv chi z).symm
  have hfun : DirichletCharacter.LFunction chi⁻¹ =
      fun z : ℂ => conj (DirichletCharacter.LFunction chi (conj z)) :=
    hinvAnalytic.eq_of_eventuallyEq hconjAnalytic <|
      eventuallyEq_of_mem
        ((isOpen_lt continuous_const continuous_re).mem_nhds
          (by norm_num : (1 : ℝ) < ((2 : ℂ).re))) heq
  simpa using congrFun hfun (conj s)

theorem LFunction_conj_of_sq_eq_one
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) (hsquare : chi ^ 2 = 1) (s : ℂ) :
    DirichletCharacter.LFunction chi (conj s) =
      conj (DirichletCharacter.LFunction chi s) := by
  have hinv : chi⁻¹ = chi :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsquare)
  simpa [hinv] using LFunction_inv_conj chi hchi s

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
open scoped ComplexConjugate
attribute [local instance] inducingEulerProductConductorNeZero

theorem IsNonprincipalNontrivialLFunctionZero.conj_of_sq_eq_one
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0))
    (hsquare : chi ^ 2 = 1) :
    (chi ≠ 1 ∧
      DirichletCharacter.completedLFunction chi.primitiveCharacter (conj rho) = 0) := by
  rw [isNonprincipalNontrivialLFunctionZero_iff chi rho] at hrho
  rw [isNonprincipalNontrivialLFunctionZero_iff chi (conj rho)]
  rcases hrho with ⟨hchi, hzero, hrePos, hreLt⟩
  refine ⟨hchi, ?_, ?_, ?_⟩
  · rw [LFunction_conj_of_sq_eq_one chi hchi hsquare rho, hzero,
      map_zero]
  · simpa using hrePos
  · simpa using hreLt

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

noncomputable def principalEulerProduct (q : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

theorem norm_natCast_cpow_neg_le_half
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) := by
  have hone : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  simpa only [hone, one_mul] using
    norm_character_mul_cpow_neg_le_half
      (1 : DirichletCharacter ℂ 1) p hp s hs

theorem principalEulerFactor_ne_zero
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have hpow : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm := norm_natCast_cpow_neg_le_half p hp s hs
  rw [hpow, norm_one] at hnorm
  linarith

theorem differentiableAt_principalEulerFactor
    (p : ℕ) (hp : p.Prime) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s :=
  ((hasDerivAt_const s (1 : ℂ)).sub
    ((hasDerivAt_neg' s).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero)))).differentiableAt

theorem principalEulerProduct_ne_zero
    (q : ℕ) (s : ℂ) (hs : 1 ≤ s.re) :
    principalEulerProduct q s ≠ 0 := by
  rw [principalEulerProduct, Finset.prod_ne_zero_iff]
  intro p hp
  exact principalEulerFactor_ne_zero p
    (Nat.prime_of_mem_primeFactors hp) s hs

theorem differentiableAt_principalEulerProduct
    (q : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (principalEulerProduct q) s := by
  unfold principalEulerProduct
  exact .fun_finsetProd fun p hp =>
    differentiableAt_principalEulerFactor p
      (Nat.prime_of_mem_primeFactors hp) s

theorem norm_logDeriv_principalEulerProduct_le_log
    (q : ℕ) [NeZero q] (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (principalEulerProduct q) s‖ ≤ Real.log q := by
  have hone (p : ℕ) : (1 : DirichletCharacter ℂ q).primitiveCharacter p = 1 := by
    have : Subsingleton (ZMod (1 : DirichletCharacter ℂ q).conductor) := by
      rw [DirichletCharacter.conductor_one]
      infer_instance
    rw [DirichletCharacter.primitiveCharacter_one]
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  have hprod : principalEulerProduct q = inducingEulerProduct (1 : DirichletCharacter ℂ q) := by
    funext z
    simp only [principalEulerProduct, inducingEulerProduct, hone, one_mul]
  rw [hprod]
  exact norm_logDeriv_inducingEulerProduct_le_log
    (1 : DirichletCharacter ℂ q) s hs

theorem norm_logDeriv_principal_LFunction_sub_riemannZeta_le_log
    {q : ℕ} [NeZero q] {s : ℂ}
    (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    ‖logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q)) s -
        logDeriv riemannZeta s‖ ≤ Real.log (q : ℝ) := by
  let P : ℂ → ℂ := principalEulerProduct q
  have heq : DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
        fun z => P z * riemannZeta z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    change DirichletCharacter.LFunctionTrivChar q z = _
    simpa [P, principalEulerProduct] using
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
        (N := q) hz
  have hP : P s ≠ 0 := principalEulerProduct_ne_zero q s hs
  have hzeta : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re hs
  have hlog :
      logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q)) s =
        logDeriv P s + logDeriv riemannZeta s := by
    calc
      logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ q)) s =
          logDeriv (fun z => P z * riemannZeta z) s := by
        rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq,
          heq.self_of_nhds]
      _ = logDeriv P s + logDeriv riemannZeta s :=
        logDeriv_mul s hP hzeta
          (differentiableAt_principalEulerProduct q s)
          (differentiableAt_riemannZeta hs1)
  rw [hlog, add_sub_cancel_right]
  exact norm_logDeriv_principalEulerProduct_le_log q s hs

theorem exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log :
    ∃ A : ℕ, 1 ≤ A ∧
      ∀ (q : ℕ) [NeZero q] (s : ℂ),
        1 ≤ s.re → s.re ≤ 2 → s ≠ 1 →
          (-logDeriv (DirichletCharacter.LFunction
            (1 : DirichletCharacter ℂ q)) s).re ≤
            ((s - 1)⁻¹).re +
              (16 * (A : ℝ) + 1) *
                Real.log ((q : ℝ) * (|s.im| + 2)) := by
  obtain ⟨A, hA, hzetaBound⟩ :=
    exists_nat_neg_logDeriv_riemannZeta_re_le_pole_add_log
  refine ⟨A, hA, ?_⟩
  intro q _ s hs1 hs2 hsne
  let T : ℝ := |s.im| + 2
  let Q : ℝ := (q : ℝ) * T
  let D : ℂ :=
    logDeriv (DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ q)) s - logDeriv riemannZeta s
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hT2 : (2 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg s.im]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (one_le_two.trans hT2)
  have hcorrection : ‖D‖ ≤ Real.log (q : ℝ) := by
    simpa [D] using
      norm_logDeriv_principal_LFunction_sub_riemannZeta_le_log hs1 hsne
  have hcorrectionRe : -D.re ≤ Real.log (q : ℝ) := by
    calc
      -D.re ≤ |D.re| := neg_le_abs _
      _ ≤ ‖D‖ := Complex.abs_re_le_norm _
      _ ≤ Real.log (q : ℝ) := hcorrection
  have hidentity :
      (-logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q)) s).re =
        (-logDeriv riemannZeta s).re - D.re := by
    simp only [Complex.neg_re, D, Complex.sub_re]
    ring_nf
  have hzeta :
      (-logDeriv riemannZeta s).re ≤
        ((s - 1)⁻¹).re + 16 * (A : ℝ) * Real.log T := by
    simpa [T] using hzetaBound s hs1 hs2 hsne
  have hraw :
      (-logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q)) s).re ≤
        ((s - 1)⁻¹).re +
          16 * (A : ℝ) * Real.log T + Real.log (q : ℝ) := by
    rw [hidentity]
    linarith
  have hlogQ : Real.log Q = Real.log (q : ℝ) + Real.log T := by
    dsimp [Q]
    exact Real.log_mul hqpos.ne' hTpos.ne'
  have hscale :
      16 * (A : ℝ) * Real.log T + Real.log (q : ℝ) ≤
        (16 * (A : ℝ) + 1) * Real.log Q := by
    rw [hlogQ]
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hAq : 0 ≤ 16 * (A : ℝ) * Real.log (q : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hA0) hlogq
    nlinarith
  calc
    (-logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ q)) s).re ≤
        ((s - 1)⁻¹).re +
          (16 * (A : ℝ) * Real.log T + Real.log (q : ℝ)) := by
      linarith
    _ ≤ ((s - 1)⁻¹).re + (16 * (A : ℝ) + 1) * Real.log Q :=
      by linarith
    _ = ((s - 1)⁻¹).re +
        (16 * (A : ℝ) + 1) *
          Real.log ((q : ℝ) * (|s.im| + 2)) := by rfl

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
open scoped ComplexConjugate

theorem re_inv_add_two_mul_I (x t : ℝ) :
    ((((x : ℂ) + (2 * t : ℝ) * I)⁻¹).re) =
      x / (x ^ 2 + 4 * t ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, zero_mul,
    I_im, mul_one, sub_zero, add_im, mul_im, add_zero]
  ring

theorem re_inv_conjugate_height (sigma : ℝ) (rho : ℂ) :
    (((((sigma : ℂ) + rho.im * I) - conj rho)⁻¹).re) =
      (sigma - rho.re) /
        ((sigma - rho.re) ^ 2 + 4 * rho.im ^ 2) := by
  have heq :
      ((sigma : ℂ) + rho.im * I) - conj rho =
        ((sigma - rho.re : ℝ) : ℂ) + (2 * rho.im : ℝ) * I := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [heq, re_inv_add_two_mul_I]

theorem principal_pole_le_half_inv
    {a t : ℝ} (ha : 0 < a) (hlarge : a ≤ 2 * |t|) :
    a / (a ^ 2 + 4 * t ^ 2) ≤ 1 / (2 * a) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := (sq_le_sq₀ ha.le (by positivity : 0 ≤ 2 * |t|)).2 hlarge
  nlinarith [sq_abs t]

theorem principal_pole_le_four_mul_conjugate
    {a x t : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxa : x ≤ 3 * a / 2) :
    a / (a ^ 2 + 4 * t ^ 2) ≤
      4 * (x / (x ^ 2 + 4 * t ^ 2)) := by
  have hx : 0 < x := ha.trans_le hax
  have hdenA : 0 < a ^ 2 + 4 * t ^ 2 := by positivity
  have hdenX : 0 < x ^ 2 + 4 * t ^ 2 := by positivity
  rw [show 4 * (x / (x ^ 2 + 4 * t ^ 2)) =
      (4 * x) / (x ^ 2 + 4 * t ^ 2) by ring,
    div_le_div_iff₀ hdenA hdenX]
  have hxaFour : x ≤ 4 * a := hxa.trans (by linarith)
  have hfirst : a * x ^ 2 ≤ 4 * x * a ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha.le hx.le) (sub_nonneg.mpr hxaFour)]
  have hsecond : 4 * a * t ^ 2 ≤ 16 * x * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sq_nonneg t)]
  nlinarith

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
open scoped ComplexConjugate
attribute [local instance] inducingEulerProductConductorNeZero

theorem one_le_LFunction_order_of_nonprincipal_zero
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q} {rho : ℂ}
    (hrho : (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0)) :
    1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction chi) rho := by
  obtain ⟨hchi, hzero, _, _⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  have hdiv := one_le_divisor_LFunction_of_zero
    (U := Set.univ) (s := rho) hchi (Set.mem_univ rho) hzero
  rw [divisor_LFunction_apply_eq_analyticOrderNatAt
    hchi (Set.mem_univ rho)] at hdiv
  exact_mod_cast hdiv

theorem exists_nat_nonprincipalNontrivialLFunctionZero_im_eq_zero_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
                rho.im = 0 := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨B, hB, hprincipal⟩ :=
    exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  let J : ℝ := 16 * (B : ℝ) + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 * (4 + 4 * K + 2 * J + 3 * C / Real.log 2)
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin :
      3 * C / Real.log 2 < m / 2 - 4 - 4 * K - 2 * J := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho hbeta
  by_contra hgamma
  let Q : ℝ := (q : ℝ) * (|rho.im| + 2)
  let L : ℝ := Real.log Q
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  let x : ℝ := sigma - rho.re
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi, hzero, hrhoPos, hrhoOne⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  have hbeta' : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
    simpa only [m, L, Q] using hbeta
  have hreciprocal : (m - 1) * L ≤ x⁻¹ := by
    simpa [x, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho.re) hmTwo.le hLpos
        hbeta' hrhoOne
  have hax : a < x := by dsimp [x, sigma]; linarith
  have hxa : x ≤ 3 * a / 2 := by
    have hmhalf : 1 / m ≤ (1 / 2 : ℝ) := by
      exact one_div_le_one_div_of_le (by norm_num) hmTwo.le
    have hnear : 1 - rho.re ≤ 1 / (m ^ 2 * L) := by
      linarith only [hbeta']
    have haRelation : 1 / (m ^ 2 * L) = a / m := by
      dsimp [a]
      field_simp [hmpos.ne', hLpos.ne']
    rw [haRelation] at hnear
    have : a / m ≤ a / 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hmhalf haPos.le
    dsimp [x, sigma]
    linarith
  let Zone : ℂ →₀ ℕ := Finsupp.single rho 1
  have hZoneSupport :
      ∀ z ∈ Zone.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single rho one_ne_zero] at hz
    simp only [Finset.mem_singleton] at hz
    subst z
    exact ⟨hrho, by simp⟩
  have horder := one_le_LFunction_order_of_nonprincipal_zero hrho
  have hZoneMult :
      ∀ z : ℂ,
        Zone z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz : z = rho
    · subst z
      simpa [Zone] using horder
    · simp [Zone, hz]
  have hchiRaw := hselected q chi hchi rho.im sigma Zone
    hsigmaOne.le hsigmaTwo.le hZoneSupport hZoneMult
  have hZoneSum :
      Zone.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          x⁻¹ := by
    calc
      _ = ((1 : ℕ) : ℝ) *
          (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
        dsimp [Zone]
        exact Finsupp.sum_single_index (a := rho) (b := 1)
          (h := fun (z : ℂ) (n : ℕ) =>
            (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
          (by norm_num)
      _ = x⁻¹ := by rw [Nat.cast_one, one_mul, re_inv_same_height]
  change Zone.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho.im * I)).re at hchiRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZoneSum, hresidual] at hchiRaw
  have hchiLower :
      (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re := by
    linarith
  let sTwo : ℂ := (sigma : ℂ) + (2 * rho.im : ℝ) * I
  have hsTwoNe : sTwo ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [sTwo] at hre
    linarith
  have hprincipalRaw := hprincipal q sTwo
    (by simpa [sTwo] using hsigmaOne.le)
    (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
  have hsTwoSub : sTwo - 1 = (a : ℂ) + (2 * rho.im : ℝ) * I := by
    apply Complex.ext <;> simp [sTwo, sigma]
  have hpoleRe : ((sTwo - 1)⁻¹).re =
      a / (a ^ 2 + 4 * rho.im ^ 2) := by
    rw [hsTwoSub, re_inv_add_two_mul_I]
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho.im
  have hsTwoIm : sTwo.im = 2 * rho.im := by simp [sTwo]
  have hprincipalLower :
      -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    have hraw :
        (-logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
          ((sTwo - 1)⁻¹).re +
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
      simpa [hsquare, J, hsTwoIm] using hprincipalRaw
    rw [hpoleRe] at hraw
    simp only [Complex.neg_re] at hraw
    have hJlog := mul_le_mul_of_nonneg_left hdoubleLog hJpos.le
    calc
      -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L ≤
          -a / (a ^ 2 + 4 * rho.im ^ 2) -
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
        nlinarith only [hJlog]
      _ ≤ (logDeriv
          (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        have hneg := neg_le_neg hraw
        simp only [neg_neg] at hneg
        calc
          -a / (a ^ 2 + 4 * rho.im ^ 2) -
              J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) =
              -(a / (a ^ 2 + 4 * rho.im ^ 2) +
                J * Real.log ((q : ℝ) * (|2 * rho.im| + 2))) := by ring
          _ ≤ (logDeriv
              (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := hneg
  have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    chi hsigmaOne rho.im
  have hevalOne :
      (sigma : ℂ) + I * rho.im = (sigma : ℂ) + rho.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho.im : ℝ) = sTwo := by
    dsimp [sTwo]
    ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re <
          3 * m * L + 3 * C := by
    have hphaseUpper :
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
            3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
      linarith only [hphase]
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hmarginPos : 0 < m / 2 - 4 - 4 * K - 2 * J :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hmargin
  have hmarginLog :
      3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m / 2 - 4 - 4 * K - 2 * J) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m / 2 - 4 - 4 * K - 2 * J) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  by_cases hlarge : a ≤ 2 * |rho.im|
  · have hpoleHalf :
        a / (a ^ 2 + 4 * rho.im ^ 2) ≤ m * L / 2 := by
      calc
        _ ≤ 1 / (2 * a) := principal_pole_le_half_inv haPos hlarge
        _ = m * L / 2 := by
          dsimp [a]
          field_simp [hmpos.ne', hLpos.ne']
    have hlower :
        (7 * m / 2 - 4 - 4 * K - 2 * J) * L ≤
          4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
      have hchiFour := mul_le_mul_of_nonneg_left hchiLower (by norm_num : (0 : ℝ) ≤ 4)
      have hprincipalHalf :
          -(m * L / 2) - 2 * J * L ≤
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        calc
          -(m * L / 2) - 2 * J * L ≤
              -(a / (a ^ 2 + 4 * rho.im ^ 2)) - 2 * J * L :=
            sub_le_sub_right (neg_le_neg hpoleHalf) _
          _ = -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L := by ring
          _ ≤ (logDeriv
              (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
            hprincipalLower
      calc
        _ = 4 * ((m - 1) * L - K * L) +
            (-(m * L / 2) - 2 * J * L) := by ring
        _ ≤ 4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
          add_le_add hchiFour hprincipalHalf
    have : 3 * m * L + 3 * C <
        (7 * m / 2 - 4 - 4 * K - 2 * J) * L := by
      calc
        3 * m * L + 3 * C = 3 * C + 3 * m * L := by ring
        _ < (m / 2 - 4 - 4 * K - 2 * J) * L + 3 * m * L :=
          by simpa [add_comm] using
            (add_lt_add_right hmarginLog (3 * m * L))
        _ = (7 * m / 2 - 4 - 4 * K - 2 * J) * L := by ring
    exact (not_lt_of_ge hlower) (hupper.trans this)
  · have hsmall : 2 * |rho.im| < a := lt_of_not_ge hlarge
    have hdist : rho ≠ conj rho := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [conj_im] at him
      exact hgamma (by linarith only [him])
    have hrhoConj := IsNonprincipalNontrivialLFunctionZero.conj_of_sq_eq_one hrho hsquare
    have horderConj := one_le_LFunction_order_of_nonprincipal_zero hrhoConj
    let Zpair : ℂ →₀ ℕ :=
      Finsupp.single rho 1 + Finsupp.single (conj rho) 1
    have hlocalConj : |(conj rho).im - rho.im| ≤ 1 := by
      rw [conj_im]
      have : |-rho.im - rho.im| = 2 * |rho.im| := by
        rw [show -rho.im - rho.im = -(2 * rho.im) by ring,
          abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [this]
      exact (hsmall.trans haLtOne).le
    have hZpairSupport :
        ∀ z ∈ Zpair.support,
          (chi ≠ 1 ∧
            DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
            |z.im - rho.im| ≤ 1 := by
      intro z hz
      rw [Finsupp.support_single_add_single hdist one_ne_zero one_ne_zero] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨hrho, by simp⟩
      · exact ⟨hrhoConj, hlocalConj⟩
    have hZpairMult :
        ∀ z : ℂ,
          Zpair z ≤ analyticOrderNatAt
            (DirichletCharacter.LFunction chi) z := by
      intro z
      by_cases hz : z = rho
      · subst z
        simpa [Zpair, hdist, hdist.symm] using horder
      · by_cases hzc : z = conj rho
        · subst z
          simpa [Zpair, hdist, hdist.symm] using horderConj
        · simp [Zpair, hz, hzc]
    have hpairRaw := hselected q chi hchi rho.im sigma Zpair
      hsigmaOne.le hsigmaTwo.le hZpairSupport hZpairMult
    let conjugateReciprocal : ℝ :=
      x / (x ^ 2 + 4 * rho.im ^ 2)
    have hZpairSum :
        Zpair.sum (fun z n =>
          (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
            x⁻¹ + conjugateReciprocal := by
      dsimp [Zpair]
      rw [Finsupp.sum_single_add_single rho (conj rho) 1 1 _ hdist]
      · simp only [Nat.cast_one, one_mul]
        rw [re_inv_same_height, re_inv_conjugate_height]
      · intro z
        simp
    change Zpair.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
        (16 * (A : ℝ) + 3) * L / 3 ≤
      (logDeriv (DirichletCharacter.LFunction chi)
        ((sigma : ℂ) + rho.im * I)).re at hpairRaw
    rw [hZpairSum, hresidual] at hpairRaw
    have hpoleCancel :
        a / (a ^ 2 + 4 * rho.im ^ 2) ≤
          4 * conjugateReciprocal := by
      dsimp [conjugateReciprocal]
      exact principal_pole_le_four_mul_conjugate haPos hax.le hxa
    have hlower :
        (4 * m - 4 - 4 * K - 2 * J) * L ≤
          4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
      have hpairSelected :
          (m - 1) * L + conjugateReciprocal - K * L ≤
            (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re := by
        linarith only [hpairRaw, hreciprocal]
      have hpairFour :=
        mul_le_mul_of_nonneg_left hpairSelected (by norm_num : (0 : ℝ) ≤ 4)
      have hprincipalPair :
          -4 * conjugateReciprocal - 2 * J * L ≤
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        calc
          -4 * conjugateReciprocal - 2 * J * L =
              -(4 * conjugateReciprocal) - 2 * J * L := by ring
          _ ≤ -(a / (a ^ 2 + 4 * rho.im ^ 2)) - 2 * J * L :=
            sub_le_sub_right (neg_le_neg hpoleCancel) _
          _ = -a / (a ^ 2 + 4 * rho.im ^ 2) - 2 * J * L := by ring
          _ ≤ (logDeriv
              (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
            hprincipalLower
      calc
        _ = 4 * ((m - 1) * L + conjugateReciprocal - K * L) +
            (-4 * conjugateReciprocal - 2 * J * L) := by ring
        _ ≤ 4 * (logDeriv (DirichletCharacter.LFunction chi)
              ((sigma : ℂ) + rho.im * I)).re +
            (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re :=
          add_le_add hpairFour hprincipalPair
    have hmLpositive : 0 < m * L := mul_pos hmpos hLpos
    have : 3 * m * L + 3 * C <
        (4 * m - 4 - 4 * K - 2 * J) * L := by
      have hstronger :
          3 * C < (m - 4 - 4 * K - 2 * J) * L := by
        calc
          3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := hmarginLog
          _ < (m - 4 - 4 * K - 2 * J) * L := by
            nlinarith only [hmLpositive]
      calc
        3 * m * L + 3 * C = 3 * C + 3 * m * L := by ring
        _ < (m - 4 - 4 * K - 2 * J) * L + 3 * m * L :=
          by simpa [add_comm] using
            (add_lt_add_right hstronger (3 * m * L))
        _ = (4 * m - 4 - 4 * K - 2 * J) * L := by ring
    exact (not_lt_of_ge hlower) (hupper.trans this)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

theorem exists_nat_nonprincipalNontrivialLFunctionZero_order_eq_one_of_sq_eq_one_of_im_eq_zero :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              rho.im = 0 →
                1 - 1 / ((M : ℝ) ^ 2 *
                  Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
                  analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho = 1 := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨B, hB, hprincipal⟩ :=
    exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  let J : ℝ := 16 * (B : ℝ) + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 * (4 + 4 * K + 2 * J + 3 * C / Real.log 2)
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin :
      3 * C / Real.log 2 < m / 2 - 4 - 4 * K - 2 * J := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho hgamma hbeta
  by_contra horderNe
  let Q : ℝ := (q : ℝ) * (|rho.im| + 2)
  let L : ℝ := Real.log Q
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  let x : ℝ := sigma - rho.re
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi, hzero, hrhoPos, hrhoOne⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho).1 hrho
  have hbeta' : 1 - 1 / (m ^ 2 * L) ≤ rho.re := by
    simpa only [m, L, Q] using hbeta
  have hreciprocal : (m - 1) * L ≤ x⁻¹ := by
    simpa [x, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho.re) hmTwo.le hLpos
        hbeta' hrhoOne
  have horderOne := one_le_LFunction_order_of_nonprincipal_zero hrho
  have horderTwo :
      2 ≤ analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho :=
    (Nat.two_le_iff _).2
      ⟨Nat.one_le_iff_ne_zero.mp horderOne, horderNe⟩
  let Ztwo : ℂ →₀ ℕ := Finsupp.single rho 2
  have hZtwoSupport :
      ∀ z ∈ Ztwo.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single rho (by norm_num : (2 : ℕ) ≠ 0)] at hz
    simp only [Finset.mem_singleton] at hz
    subst z
    exact ⟨hrho, by simp⟩
  have hZtwoMult :
      ∀ z : ℂ,
        Ztwo z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz : z = rho
    · subst z
      simpa [Ztwo] using horderTwo
    · simp [Ztwo, hz]
  have htwoRaw := hselected q chi hchi rho.im sigma Ztwo
    hsigmaOne.le hsigmaTwo.le hZtwoSupport hZtwoMult
  have hZtwoSum :
      Ztwo.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) =
          2 * x⁻¹ := by
    calc
      _ = ((2 : ℕ) : ℝ) *
          (((((sigma : ℂ) + rho.im * I) - rho)⁻¹).re) := by
        dsimp [Ztwo]
        exact Finsupp.sum_single_index (a := rho) (b := 2)
          (h := fun (z : ℂ) (n : ℕ) =>
            (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re))
          (by norm_num)
      _ = 2 * x⁻¹ := by rw [Nat.cast_ofNat, re_inv_same_height]
  change Ztwo.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho.im * I)).re at htwoRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZtwoSum, hresidual] at htwoRaw
  have hchiLower :
      2 * (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re := by
    linarith
  let sTwo : ℂ := (sigma : ℂ) + (2 * rho.im : ℝ) * I
  have hsTwoNe : sTwo ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [sTwo] at hre
    linarith
  have hprincipalRaw := hprincipal q sTwo
    (by simpa [sTwo] using hsigmaOne.le)
    (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
  have hsTwoSub : sTwo - 1 =
      (a : ℂ) + (2 * rho.im : ℝ) * I := by
    apply Complex.ext <;> simp [sTwo, sigma]
  have hpoleRe : ((sTwo - 1)⁻¹).re = m * L := by
    rw [hsTwoSub, re_inv_add_two_mul_I, hgamma]
    norm_num
    dsimp [a]
    field_simp [hmpos.ne', hLpos.ne']
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho.im
  have hsTwoIm : sTwo.im = 2 * rho.im := by simp [sTwo]
  have hprincipalLower :
      -m * L - 2 * J * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    have hraw :
        (-logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
          ((sTwo - 1)⁻¹).re +
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
      simpa [hsquare, J, hsTwoIm] using hprincipalRaw
    rw [hpoleRe] at hraw
    simp only [Complex.neg_re] at hraw
    have hJlog := mul_le_mul_of_nonneg_left hdoubleLog hJpos.le
    calc
      -m * L - 2 * J * L ≤
          -m * L -
            J * Real.log ((q : ℝ) * (|2 * rho.im| + 2)) := by
        nlinarith only [hJlog]
      _ ≤ (logDeriv
          (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        linarith only [hraw]
  have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    chi hsigmaOne rho.im
  have hevalOne :
      (sigma : ℂ) + I * rho.im = (sigma : ℂ) + rho.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho.im : ℝ) = sTwo := by
    dsimp [sTwo]
    ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re <
          3 * m * L + 3 * C := by
    have hphaseUpper :
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
            3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
      linarith only [hphase]
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hmarginPos : 0 < m / 2 - 4 - 4 * K - 2 * J :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hmargin
  have hmarginLog :
      3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m / 2 - 4 - 4 * K - 2 * J) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m / 2 - 4 - 4 * K - 2 * J) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  have hlower :
      (7 * m - 8 - 4 * K - 2 * J) * L ≤
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    nlinarith only [hchiLower, hprincipalLower]
  have hstrict :
      3 * m * L + 3 * C <
        (7 * m - 8 - 4 * K - 2 * J) * L := by
    nlinarith only [hmarginLog, hmTwo, hLpos]
  exact (not_lt_of_ge hlower) (hupper.trans hstrict)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem near_one_of_le
    {m M : ℕ} {L beta : ℝ} (hm : 1 ≤ m) (hmM : m ≤ M)
    (hL : 0 < L)
    (hnear : 1 - 1 / ((M : ℝ) ^ 2 * L) ≤ beta) :
    1 - 1 / ((m : ℝ) ^ 2 * L) ≤ beta := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_trans ?_ hnear
  gcongr

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
attribute [local instance] inducingEulerProductConductorNeZero

theorem exists_nat_nonprincipalNontrivialLFunctionZero_real_simple_of_sq_eq_one :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) →
              1 - 1 / ((M : ℝ) ^ 2 *
                Real.log ((q : ℝ) * (|rho.im| + 2))) ≤ rho.re →
                rho.im = 0 ∧
                  analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho = 1 := by
  obtain ⟨Mnonreal, hMnonreal, hnonreal⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_im_eq_zero_of_sq_eq_one
  obtain ⟨Msimple, hMsimple, hsimple⟩ :=
    exists_nat_nonprincipalNontrivialLFunctionZero_order_eq_one_of_sq_eq_one_of_im_eq_zero
  let M := max Mnonreal Msimple
  have hMtwo : 2 ≤ M := hMnonreal.trans (le_max_left _ _)
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho hsquare hrho hnear
  let L : ℝ := Real.log ((q : ℝ) * (|rho.im| + 2))
  have hscale : (2 : ℝ) ≤ (q : ℝ) * (|rho.im| + 2) :=
    two_le_level_height (q := q) rho.im
  have hLpos : 0 < L := by
    dsimp [L]
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two hscale)
  have hnearNonreal :
      1 - 1 / ((Mnonreal : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMnonreal) (le_max_left _ _) hLpos
    simpa only [M, L] using hnear
  have him := hnonreal q chi rho hsquare hrho
    (by simpa only [L] using hnearNonreal)
  have hnearSimple :
      1 - 1 / ((Msimple : ℝ) ^ 2 * L) ≤ rho.re := by
    apply near_one_of_le (one_le_two.trans hMsimple) (le_max_right _ _) hLpos
    simpa only [M, L] using hnear
  exact ⟨him, hsimple q chi rho hsquare hrho him
    (by simpa only [L] using hnearSimple)⟩

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

theorem exists_nat_nonprincipalNontrivialLFunctionZero_eq_of_sq_eq_one_of_im_eq_zero :
    ∃ M : ℕ, 2 ≤ M ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q) (rho1 rho2 : ℂ),
          chi ^ 2 = 1 →
            (chi ≠ 1 ∧
              DirichletCharacter.completedLFunction chi.primitiveCharacter rho1 = 0) →
              (chi ≠ 1 ∧
                DirichletCharacter.completedLFunction chi.primitiveCharacter rho2 = 0) →
                rho1.im = 0 →
                  rho2.im = 0 →
                    1 - 1 / ((M : ℝ) ^ 2 *
                      Real.log ((q : ℝ) * (|rho1.im| + 2))) ≤ rho1.re →
                      1 - 1 / ((M : ℝ) ^ 2 *
                        Real.log ((q : ℝ) * (|rho2.im| + 2))) ≤ rho2.re →
                        rho1 = rho2 := by
  obtain ⟨A, hA, hselected⟩ :=
    exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  obtain ⟨B, hB, hprincipal⟩ :=
    exists_nat_neg_logDeriv_principal_LFunction_re_le_pole_add_log
  obtain ⟨C, hC, hzeta⟩ :=
    exists_pos_neg_logDeriv_riemannZeta_re_lt_inv_sub_one_add
  let K : ℝ := (16 * (A : ℝ) + 3) / 3
  let J : ℝ := 16 * (B : ℝ) + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos one_lt_two
  let R : ℝ := 2 * (4 + 4 * K + 2 * J + 3 * C / Real.log 2)
  let D : ℝ := max 2 (max (1 / Real.log 2) R)
  obtain ⟨M, hM⟩ := exists_nat_gt D
  let m : ℝ := M
  have hmTwo : (2 : ℝ) < m := by
    dsimp [m]
    exact (le_max_left 2 (max (1 / Real.log 2) R)).trans_lt
      (by simpa [D] using hM)
  have hMtwo : 2 ≤ M := by
    have hcast : (2 : ℝ) ≤ (M : ℝ) := by simpa [m] using hmTwo.le
    exact_mod_cast hcast
  have hmInvLog : 1 / Real.log 2 < m := by
    dsimp [m]
    exact ((le_max_left (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmThreshold : R < m := by
    dsimp [m]
    exact ((le_max_right (1 / Real.log 2) R).trans
      (le_max_right 2 _)).trans_lt (by simpa [D] using hM)
  have hmLogTwo : 1 < m * Real.log 2 := by
    calc
      1 = (1 / Real.log 2) * Real.log 2 := by field_simp
      _ < m * Real.log 2 := mul_lt_mul_of_pos_right hmInvLog hlogTwo
  have hmargin :
      3 * C / Real.log 2 < m / 2 - 4 - 4 * K - 2 * J := by
    dsimp [R] at hmThreshold
    linarith
  refine ⟨M, hMtwo, ?_⟩
  intro q _ chi rho1 rho2 hsquare hrho1 hrho2 him1 him2 hbeta1 hbeta2
  by_contra hdistinct
  let Q : ℝ := (q : ℝ) * (|rho1.im| + 2)
  let L : ℝ := Real.log Q
  let a : ℝ := 1 / (m * L)
  let sigma : ℝ := 1 + a
  let x1 : ℝ := sigma - rho1.re
  let x2 : ℝ := sigma - rho2.re
  have hQtwo : (2 : ℝ) ≤ Q := by
    simpa [Q] using two_le_level_height (q := q) rho1.im
  have hlogLower : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log zero_lt_two hQtwo
  have hLpos : 0 < L := hlogTwo.trans_le hlogLower
  have hmpos : 0 < m := by linarith
  have hmLpos : 0 < m * L := mul_pos hmpos hLpos
  have hmLone : 1 < m * L :=
    hmLogTwo.trans_le (mul_le_mul_of_nonneg_left hlogLower hmpos.le)
  have haPos : 0 < a := by dsimp [a]; positivity
  have haLtOne : a < 1 := by
    dsimp [a]
    rw [one_div]
    exact (inv_lt_one₀ hmLpos).2 hmLone
  have hsigmaOne : 1 < sigma := by dsimp [sigma]; linarith
  have hsigmaTwo : sigma < 2 := by dsimp [sigma]; linarith
  obtain ⟨hchi, _, _, hrho1One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho1).1 hrho1
  obtain ⟨_, _, _, hrho2One⟩ :=
    (isNonprincipalNontrivialLFunctionZero_iff chi rho2).1 hrho2
  have hbeta1' : 1 - 1 / (m ^ 2 * L) ≤ rho1.re := by
    simpa only [m, L, Q] using hbeta1
  have hbeta2' : 1 - 1 / (m ^ 2 * L) ≤ rho2.re := by
    simpa only [m, L, Q, him1, him2, abs_zero] using hbeta2
  have hreciprocal1 : (m - 1) * L ≤ x1⁻¹ := by
    simpa [x1, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho1.re) hmTwo.le hLpos
        hbeta1' hrho1One
  have hreciprocal2 : (m - 1) * L ≤ x2⁻¹ := by
    simpa [x2, sigma, a] using mul_sub_one_le_inv_one_add_inv_sub
      (m := m) (L := L) (beta := rho2.re) hmTwo.le hLpos
        hbeta2' hrho2One
  let Zpair : ℂ →₀ ℕ :=
    Finsupp.single rho1 1 + Finsupp.single rho2 1
  have hlocal : |rho2.im - rho1.im| ≤ 1 := by simp [him1, him2]
  have hZpairSupport :
      ∀ z ∈ Zpair.support,
        (chi ≠ 1 ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter z = 0) ∧
          |z.im - rho1.im| ≤ 1 := by
    intro z hz
    rw [Finsupp.support_single_add_single hdistinct one_ne_zero one_ne_zero] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨hrho1, by simp⟩
    · exact ⟨hrho2, hlocal⟩
  have horder1 := one_le_LFunction_order_of_nonprincipal_zero hrho1
  have horder2 := one_le_LFunction_order_of_nonprincipal_zero hrho2
  have hZpairMult :
      ∀ z : ℂ,
        Zpair z ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi) z := by
    intro z
    by_cases hz1 : z = rho1
    · subst z
      simpa [Zpair, hdistinct, Ne.symm hdistinct] using horder1
    · by_cases hz2 : z = rho2
      · subst z
        simpa [Zpair, hdistinct, Ne.symm hdistinct] using horder2
      · simp [Zpair, hz1, hz2]
  have hpairRaw := hselected q chi hchi rho1.im sigma Zpair
    hsigmaOne.le hsigmaTwo.le hZpairSupport hZpairMult
  have hsameHeight : rho1.im = rho2.im := him1.trans him2.symm
  have hZpairSum :
      Zpair.sum (fun z n =>
        (n : ℝ) * (((((sigma : ℂ) + rho1.im * I) - z)⁻¹).re)) =
          x1⁻¹ + x2⁻¹ := by
    dsimp [Zpair]
    rw [Finsupp.sum_single_add_single rho1 rho2 1 1 _ hdistinct]
    · simp only [Nat.cast_one, one_mul]
      rw [re_inv_same_height, hsameHeight, re_inv_same_height]
    · intro z
      simp
  change Zpair.sum (fun z n =>
      (n : ℝ) * (((((sigma : ℂ) + rho1.im * I) - z)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * L / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi)
      ((sigma : ℂ) + rho1.im * I)).re at hpairRaw
  have hresidual : (16 * (A : ℝ) + 3) * L / 3 = K * L := by
    dsimp [K]
    ring
  rw [hZpairSum, hresidual] at hpairRaw
  have hchiLower :
      2 * (m - 1) * L - K * L ≤
        (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho1.im * I)).re := by
    linarith only [hpairRaw, hreciprocal1, hreciprocal2]
  let sTwo : ℂ := (sigma : ℂ) + (2 * rho1.im : ℝ) * I
  have hsTwoNe : sTwo ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp [sTwo] at hre
    linarith
  have hprincipalRaw := hprincipal q sTwo
    (by simpa [sTwo] using hsigmaOne.le)
    (by simpa [sTwo] using hsigmaTwo.le) hsTwoNe
  have hsTwoSub : sTwo - 1 =
      (a : ℂ) + (2 * rho1.im : ℝ) * I := by
    apply Complex.ext <;> simp [sTwo, sigma]
  have hpoleRe : ((sTwo - 1)⁻¹).re = m * L := by
    rw [hsTwoSub, re_inv_add_two_mul_I, him1]
    norm_num
    dsimp [a]
    field_simp [hmpos.ne', hLpos.ne']
  have hdoubleLog :
      Real.log ((q : ℝ) * (|2 * rho1.im| + 2)) ≤ 2 * L := by
    simpa [L, Q] using log_doubled_height_le_two_mul_log (q := q) rho1.im
  have hsTwoIm : sTwo.im = 2 * rho1.im := by simp [sTwo]
  have hprincipalLower :
      -m * L - 2 * J * L ≤
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    have hraw :
        (-logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
          ((sTwo - 1)⁻¹).re +
            J * Real.log ((q : ℝ) * (|2 * rho1.im| + 2)) := by
      simpa [hsquare, J, hsTwoIm] using hprincipalRaw
    rw [hpoleRe] at hraw
    simp only [Complex.neg_re] at hraw
    have hJlog := mul_le_mul_of_nonneg_left hdoubleLog hJpos.le
    calc
      -m * L - 2 * J * L ≤
          -m * L - J * Real.log ((q : ℝ) * (|2 * rho1.im| + 2)) := by
        nlinarith only [hJlog]
      _ ≤ (logDeriv
          (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
        linarith only [hraw]
  have hphase := three_four_one_zeta_neg_logDeriv_LFunction_nonneg
    chi hsigmaOne rho1.im
  have hevalOne :
      (sigma : ℂ) + I * rho1.im = (sigma : ℂ) + rho1.im * I := by ring
  have hevalTwo :
      (sigma : ℂ) + I * (2 * rho1.im : ℝ) = sTwo := by
    dsimp [sTwo]
    ring
  rw [hevalOne, hevalTwo] at hphase
  simp only [Complex.neg_re] at hphase
  have hpoleSigma : (sigma - 1)⁻¹ = m * L := by
    have heq : sigma - 1 = (m * L)⁻¹ := by
      dsimp [sigma, a]
      rw [one_div]
      ring
    rw [heq, inv_inv]
  have hzetaBound := hzeta sigma hsigmaOne hsigmaTwo
  rw [hpoleSigma] at hzetaBound
  have hzetaBound' :
      -(logDeriv riemannZeta (sigma : ℂ)).re < m * L + C := by
    simpa only [Complex.neg_re] using hzetaBound
  have hupper :
      4 * (logDeriv (DirichletCharacter.LFunction chi)
          ((sigma : ℂ) + rho1.im * I)).re +
        (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re <
          3 * m * L + 3 * C := by
    have hphaseUpper :
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho1.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re ≤
            3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := by
      linarith only [hphase]
    calc
      _ ≤ 3 * (-(logDeriv riemannZeta (sigma : ℂ)).re) := hphaseUpper
      _ < 3 * (m * L + C) :=
        mul_lt_mul_of_pos_left hzetaBound' (by norm_num)
      _ = 3 * m * L + 3 * C := by ring
  have hmarginPos : 0 < m / 2 - 4 - 4 * K - 2 * J :=
    (div_pos (mul_pos (by norm_num) hC) hlogTwo).trans hmargin
  have hmarginLog :
      3 * C < (m / 2 - 4 - 4 * K - 2 * J) * L := by
    calc
      3 * C = (3 * C / Real.log 2) * Real.log 2 := by field_simp
      _ < (m / 2 - 4 - 4 * K - 2 * J) * Real.log 2 :=
        mul_lt_mul_of_pos_right hmargin hlogTwo
      _ ≤ (m / 2 - 4 - 4 * K - 2 * J) * L :=
        mul_le_mul_of_nonneg_left hlogLower hmarginPos.le
  have hlower :
      (7 * m - 8 - 4 * K - 2 * J) * L ≤
        4 * (logDeriv (DirichletCharacter.LFunction chi)
            ((sigma : ℂ) + rho1.im * I)).re +
          (logDeriv (DirichletCharacter.LFunction (chi ^ 2)) sTwo).re := by
    nlinarith only [hchiLower, hprincipalLower]
  have hstrict :
      3 * m * L + 3 * C <
        (7 * m - 8 - 4 * K - 2 * J) * L := by
    nlinarith only [hmarginLog, hmTwo, hLpos]
  exact (not_lt_of_ge hlower) (hupper.trans hstrict)

end PrimeGap186
