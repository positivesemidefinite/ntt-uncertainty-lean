/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.VaughanCoefficients

/-! Twisted von Mangoldt sums, their scalar majorants and the Abel envelope. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped ArithmeticFunction.vonMangoldt

theorem vaughanLambdaTwo_apply (V : ℝ) (n : ℕ) :
    (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n =
      ∑ hd ∈ n.divisorsAntidiagonal.filter
        (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
        (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 := by
  rw [show arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log =
      ArithmeticFunction.log *
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) by
    rw [mul_comm], ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro hd _hhd
  by_cases hdV : (hd.2 : ℝ) ≤ V
  · simp [arithmeticFunctionLowCutoff, hdV, mul_comm]
  · simp [arithmeticFunctionLowCutoff, hdV]

noncomputable def vaughanTwistedSumOne
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
    χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

noncomputable def vaughanTwistedSumTwo
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((∑ hd ∈ n.divisorsAntidiagonal.filter
          (fun hd : ℕ × ℕ ↦ (hd.2 : ℝ) ≤ V),
          (ArithmeticFunction.moebius hd.2 : ℝ) * Real.log hd.1 : ℝ) : ℂ)

noncomputable def vaughanTwistedSumThree
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ tr ∈ n.divisorsAntidiagonal,
          ∑ md ∈ tr.1.divisorsAntidiagonal.filter
            (fun md : ℕ × ℕ ↦
              (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
            ArithmeticFunction.vonMangoldt md.1 *
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 : ℝ) : ℂ)

noncomputable def vaughanTwistedSumFour
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 y,
    χ n *
      ((-∑ mk ∈ n.divisorsAntidiagonal.filter
          (fun mk : ℕ × ℕ ↦
            U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
          ArithmeticFunction.vonMangoldt mk.1 *
            ∑ d ∈ mk.2.divisors.filter
              (fun d : ℕ ↦ (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ)

theorem norm_vaughanTwistedSumOne_le_cutoffSum
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumOne U y q χ‖ ≤
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
        ArithmeticFunction.vonMangoldt n := by
  unfold vaughanTwistedSumOne
  apply norm_sum_le_of_le
  intro n _hn
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)

theorem vaughanTwistedSumOne_cutoffSum_le_psi (U : ℝ) (y : ℕ) :
    (∑ n ∈ (Finset.Icc 1 y).filter (fun n : ℕ ↦ (n : ℝ) ≤ U),
      ArithmeticFunction.vonMangoldt n) ≤ Chebyshev.psi U := by
  rw [Chebyshev.psi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnBounds := Finset.mem_Icc.mp hn'.1
    exact Finset.mem_Ioc.mpr
      ⟨Nat.zero_lt_one.trans_le hnBounds.1, Nat.le_floor hn'.2⟩
  · intro n _hn _hnnot
    exact ArithmeticFunction.vonMangoldt_nonneg

theorem norm_vaughanTwistedSumOne_le_psi
    (U : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumOne U y q χ‖ ≤ Chebyshev.psi U :=
  (norm_vaughanTwistedSumOne_le_cutoffSum U y q χ).trans
    (vaughanTwistedSumOne_cutoffSum_le_psi U y)

noncomputable def vaughanTwistedSumOneEndpointMaximum
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumOne U y q χ‖)
  else 0

theorem vaughanTwistedSumOneEndpointMaximum_le_psi
    (U : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    vaughanTwistedSumOneEndpointMaximum U x q χ ≤ Chebyshev.psi U := by
  unfold vaughanTwistedSumOneEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_le
    intro y _hy
    exact norm_vaughanTwistedSumOne_le_psi U y q χ
  · exact Chebyshev.psi_nonneg U

theorem sum_weightedPrimitiveVaughanTwistedSumOneEndpointMaximum_le
    {U B : ℝ} (hB : Chebyshev.psi U ≤ B) (x Q : ℕ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
      B * (Q : ℝ) ^ 2 := by
  have hBnonneg : 0 ≤ B := (Chebyshev.psi_nonneg U).trans hB
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 0 Q, (q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Ioc.mp hq).1
      have hphi : 0 < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hqpos
      have hmass :
          (∑ χ : primitiveCharacters q,
            vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
            (q.totient : ℝ) * B := by
        calc
          (∑ χ : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
              ∑ _χ : primitiveCharacters q, B := by
            apply Finset.sum_le_sum
            intro χ _hχ
            exact (vaughanTwistedSumOneEndpointMaximum_le_psi
              U x q χ.1).trans hB
          _ = (Fintype.card (primitiveCharacters q) : ℝ) * B := by
            simp
          _ ≤ (q.totient : ℝ) * B := by
            gcongr
            exact_mod_cast card_primitiveCharacters_le_totient hqpos
      calc
        (q : ℝ) / (q.totient : ℝ) *
            (∑ χ : primitiveCharacters q,
              vaughanTwistedSumOneEndpointMaximum U x q χ.1) ≤
            (q : ℝ) / (q.totient : ℝ) *
              ((q.totient : ℝ) * B) := by
          gcongr
        _ = (q : ℝ) * B := by field_simp
    _ ≤ ∑ _q ∈ Finset.Ioc 0 Q, (Q : ℝ) * B := by
      apply Finset.sum_le_sum
      intro q hq
      gcongr
      exact_mod_cast (Finset.mem_Ioc.mp hq).2
    _ = B * (Q : ℝ) ^ 2 := by
      simp [Nat.card_Ioc]
      ring

theorem primitiveRawEndpointMaximum_le_psi
    (x q : ℕ) (chi : primitiveCharacters q) :
    primitiveRawEndpointMaximum x q chi ≤ Chebyshev.psi x := by
  unfold primitiveRawEndpointMaximum
  split_ifs with hx
  · apply Finset.sup'_le
    intro y hy
    exact (norm_twistedChebyshevSum_le_psi y q chi.1).trans
      (Chebyshev.psi_mono (by
        exact_mod_cast (Finset.mem_Icc.mp hy).2))
  · exact Chebyshev.psi_nonneg x

theorem sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
    {A U V : ℝ} (_hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x alpha : ℕ) :
    (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
      2 * A * (2 ^ alpha : ℕ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
  let M : ℕ := 2 ^ alpha
  have hMpos : 0 < M := by
    dsimp only [M]
    positivity
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlogNonneg : 0 ≤ Real.log (2 * (M : ℝ)) := by
    apply Real.log_nonneg
    have hMoneNat : 1 ≤ M := by omega
    have hMone : (1 : ℝ) ≤ M := by exact_mod_cast hMoneNat
    nlinarith
  have hsupport (m : ℕ)
      (hm : m ∈ vaughanFourthDyadicMIndices U V x alpha) :
      0 < m ∧ m ≤ 2 * M := by
    rcases Finset.mem_filter.mp hm with ⟨hmBlock, _hmCutoffs⟩
    rcases Finset.mem_Ioc.mp hmBlock with ⟨hMlt, hmUpper⟩
    refine ⟨hMpos.trans hMlt, ?_⟩
    simpa only [M, dyadicBlock, pow_succ, Nat.succ_eq_add_one,
      Nat.mul_comm] using hmUpper
  have hpoint (m : ℕ)
      (hm : m ∈ vaughanFourthDyadicMIndices U V x alpha) :
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2 ≤
        ArithmeticFunction.vonMangoldt m * Real.log (2 * (M : ℝ)) := by
    have hmBounds := hsupport m hm
    have hmPosReal : 0 < (m : ℝ) := by exact_mod_cast hmBounds.1
    have hmUpperReal : (m : ℝ) ≤ 2 * (M : ℝ) := by
      exact_mod_cast hmBounds.2
    simp only [Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_two]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hmPosReal hmUpperReal)
  have hprefix :
      (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
        ArithmeticFunction.vonMangoldt m) ≤
        Chebyshev.psi ((2 * M : ℕ) : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact Finset.mem_Ioc.mpr (hsupport m hm)
    · intro m _hm _hmNot
      exact ArithmeticFunction.vonMangoldt_nonneg
  calc
    (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
        ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
        ∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
          ArithmeticFunction.vonMangoldt m * Real.log (2 * (M : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact hpoint m hm
    _ = (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
          ArithmeticFunction.vonMangoldt m) * Real.log (2 * (M : ℝ)) := by
      rw [Finset.sum_mul]
    _ ≤ Chebyshev.psi ((2 * M : ℕ) : ℝ) *
        Real.log (2 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hprefix hlogNonneg
    _ ≤ (A * ((2 * M : ℕ) : ℝ)) * Real.log (2 * (M : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hlogNonneg
      exact hpsi _ (by positivity)
    _ = 2 * A * (M : ℝ) * Real.log (2 * (M : ℝ)) := by
      push_cast
      ring
    _ = 2 * A * (2 ^ alpha : ℕ) *
        Real.log (2 * ((2 ^ alpha : ℕ) : ℝ)) := by
      rfl

theorem sqrt_sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
    {A U V : ℝ} (hA : 0 ≤ A)
    (hpsi : ∀ z : ℝ, 0 ≤ z → Chebyshev.psi z ≤ A * z)
    (x alpha : ℕ) :
    Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
      Real.sqrt 2 * Real.sqrt A * Real.sqrt ((2 ^ alpha : ℕ) : ℝ) *
        Real.sqrt (Real.log (2 * ((2 ^ alpha : ℕ) : ℝ))) := by
  let M : ℕ := 2 ^ alpha
  have hMnonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have henergy :=
    sum_norm_sq_vonMangoldt_vaughanFourthDyadic_le_of_psi
      (A := A) (U := U) (V := V) hA hpsi x alpha
  change Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
    Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
      Real.sqrt (Real.log (2 * (M : ℝ)))
  change (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
      ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
    2 * A * (M : ℝ) * Real.log (2 * (M : ℝ)) at henergy
  calc
    Real.sqrt (∑ m ∈ vaughanFourthDyadicMIndices U V x alpha,
        ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ ^ 2) ≤
        Real.sqrt (2 * A * (M : ℝ) * Real.log (2 * (M : ℝ))) :=
      Real.sqrt_le_sqrt henergy
    _ = Real.sqrt (2 * (A * ((M : ℝ) * Real.log (2 * (M : ℝ))))) := by
      congr 1
      ring
    _ = Real.sqrt 2 * Real.sqrt (A *
        ((M : ℝ) * Real.log (2 * (M : ℝ)))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = Real.sqrt 2 * (Real.sqrt A *
        Real.sqrt ((M : ℝ) * Real.log (2 * (M : ℝ)))) := by
      rw [Real.sqrt_mul hA]
    _ = Real.sqrt 2 * Real.sqrt A * Real.sqrt (M : ℝ) *
        Real.sqrt (Real.log (2 * (M : ℝ))) := by
      rw [Real.sqrt_mul hMnonneg]
      ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem sum_primitiveCenteredEndpointMaximum_eq_raw
    (x : ℕ) {d : ℕ} (hd : 1 < d) :
    (∑ ψ : primitiveCharacters d,
      primitiveCenteredEndpointMaximum x d ψ) =
      ∑ ψ : primitiveCharacters d,
        primitiveRawEndpointMaximum x d ψ := by
  apply Fintype.sum_congr
  intro ψ
  exact primitiveCenteredEndpointMaximum_eq_raw x hd ψ

theorem vaughanTwistedSumTwo_eq_divisorLogSums
    (V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    vaughanTwistedSumTwo V y q χ =
      ∑ d ∈ vaughanSecondTermIndices V y,
        ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
          ∑ h ∈ Finset.Icc 1 (y / d),
            χ h * (Real.log h : ℂ) := by
  unfold vaughanTwistedSumTwo
  rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
    simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  calc
    (∑ n ∈ Finset.Ioc 0 y,
        ∑ p ∈ n.divisorsAntidiagonal.filter
            (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V),
          χ n *
            (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
              (Real.log p.1 : ℂ))) =
        ∑ n ∈ Finset.Ioc 0 y,
          ∑ p ∈ n.divisorsAntidiagonal,
            if (p.2 : ℝ) ≤ V then
              χ (p.1 * p.2) *
                (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                  (Real.log p.1 : ℂ))
            else 0 := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
      simp only [Nat.cast_mul]
    _ = ∑ p ∈ vaughanSecondTermFactorPairs y,
          if (p.2 : ℝ) ≤ V then
            χ (p.1 * p.2) *
              (((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) *
                (Real.log p.1 : ℂ))
          else 0 :=
      sum_divisorsAntidiagonal_up_to_eq_sum_secondTermFactorPairs
        (fun h d ↦ if (d : ℝ) ≤ V then
          χ (h * d) *
            (((ArithmeticFunction.moebius d : ℝ) : ℂ) *
              (Real.log h : ℂ))
          else 0)
    _ = ∑ p ∈ (vaughanSecondTermFactorPairs y).filter
            (fun p ↦ (p.2 : ℝ) ≤ V),
          ((ArithmeticFunction.moebius p.2 : ℝ) : ℂ) * χ p.2 *
            (χ p.1 * (Real.log p.1 : ℂ)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases hpV : (p.2 : ℝ) ≤ V
      · rw [if_pos hpV, if_pos hpV, map_mul]
        ring
      · rw [if_neg hpV, if_neg hpV]
    _ = ∑ d ∈ vaughanSecondTermIndices V y,
          ∑ h ∈ Finset.Icc 1 (y / d),
            ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
              (χ h * (Real.log h : ℂ)) :=
      Finset.sum_finset_product_right'
        ((vaughanSecondTermFactorPairs y).filter
          (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ≤ V))
        (vaughanSecondTermIndices V y)
        (fun d ↦ Finset.Icc 1 (y / d))
        mem_secondTermFactorPairs_filter_iff
        (f := fun h d ↦
          ((ArithmeticFunction.moebius d : ℝ) : ℂ) * χ d *
            (χ h * (Real.log h : ℂ)))

theorem norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum
    {V : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
      Real.log y *
        ∑ d ∈ vaughanSecondTermIndices V y,
          dirichletCharacterSuffixMaximum y (y / d) q χ := by
  rw [vaughanTwistedSumTwo_eq_divisorLogSums]
  conv_rhs => rw [Finset.mul_sum]
  apply norm_sum_le_of_le
  intro d _hd
  have hmu : ‖((ArithmeticFunction.moebius d : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) hmu).trans (χ.norm_le_one d))).trans
      (norm_sum_character_mul_log_le_log_mul_suffixMaximum
        (H := y / d) (x := y) (Nat.div_le_self y d) hy χ)

theorem norm_vaughanTwistedSumTwo_le_card_mul_of_intervalBound
    {V C : ℝ} {y q : ℕ} (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ vaughanSecondTermIndices V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖dirichletCharacterIntervalSum a (y / d) q χ‖ ≤ C) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
      Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hmax (d : ℕ) (hd : d ∈ vaughanSecondTermIndices V y) :
      dirichletCharacterSuffixMaximum y (y / d) q χ ≤ C := by
    rw [dirichletCharacterSuffixMaximum, dif_pos hy]
    apply Finset.sup'_le
    intro a ha
    exact hinterval d hd a ha
  calc
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
        Real.log y *
          ∑ d ∈ vaughanSecondTermIndices V y,
            dirichletCharacterSuffixMaximum y (y / d) q χ :=
      norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum hy χ
    _ ≤ Real.log y *
        ∑ _d ∈ vaughanSecondTermIndices V y, C := by
      gcongr with d hd
      exact hmax d hd
    _ = Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := by
      simp [mul_assoc]

theorem norm_vaughanTwistedSumTwo_le_cutoff_mul_of_intervalBound
    {V C : ℝ} {y q : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (hC : 0 ≤ C) (χ : DirichletCharacter ℂ q)
    (hinterval :
      ∀ d ∈ vaughanSecondTermIndices V y,
        ∀ a ∈ Finset.Icc 1 y,
          ‖dirichletCharacterIntervalSum a (y / d) q χ‖ ≤ C) :
    ‖vaughanTwistedSumTwo V y q χ‖ ≤ V * Real.log y * C := by
  have hcard := norm_vaughanTwistedSumTwo_le_card_mul_of_intervalBound
    hy χ hinterval
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
  have hcardCut := card_vaughanSecondTermIndices_le_cutoff hV y
  calc
    ‖vaughanTwistedSumTwo V y q χ‖ ≤
        Real.log y * ((vaughanSecondTermIndices V y).card : ℝ) * C := hcard
    _ ≤ Real.log y * V * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcardCut hlog) hC
    _ = V * Real.log y * C := by ring

theorem norm_vaughanTwistedSumTwo_level_one_le_endpoint_mul_log_mul_one_add_log
    {V : ℝ} {y : ℕ} (hV : 1 ≤ V) (hy : 1 ≤ y)
    (chi : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
      (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
  have hlogy : 0 ≤ Real.log (y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hy)
  have hsuffix (d : ℕ) (hd : d ∈ vaughanSecondTermIndices V y) :
      dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
        (y : ℝ) * ((d : ℝ))⁻¹ := by
    have hmax :
        dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := by
      rw [dirichletCharacterSuffixMaximum, dif_pos hy]
      apply Finset.sup'_le
      intro a ha
      exact norm_dirichletCharacterIntervalSum_level_one_le_upper
        (Finset.mem_Icc.mp ha).1 chi
    calc
      dirichletCharacterSuffixMaximum y (y / d) 1 chi ≤
          ((y / d : ℕ) : ℝ) := hmax
      _ ≤ (y : ℝ) / (d : ℝ) := Nat.cast_div_le
      _ = (y : ℝ) * ((d : ℝ))⁻¹ := by rw [div_eq_mul_inv]
  calc
    ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
        Real.log (y : ℝ) *
          ∑ d ∈ vaughanSecondTermIndices V y,
            dirichletCharacterSuffixMaximum y (y / d) 1 chi :=
      norm_vaughanTwistedSumTwo_le_log_mul_sum_suffixMaximum hy chi
    _ ≤ Real.log (y : ℝ) *
        ∑ d ∈ vaughanSecondTermIndices V y,
          (y : ℝ) * ((d : ℝ))⁻¹ := by
      gcongr with d hd
      exact hsuffix d hd
    _ = (y : ℝ) * Real.log (y : ℝ) *
        ∑ d ∈ vaughanSecondTermIndices V y, ((d : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) := by
      gcongr
      exact sum_inv_vaughanSecondTermIndices_le_one_add_log hV y

theorem norm_vaughanTwistedSumTwo_level_one_lt_endpoint_mul_log_sq
    {V : ℝ} {x y : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (chi : DirichletCharacter ℂ 1) :
    ‖vaughanTwistedSumTwo V y 1 chi‖ <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hxpos : (0 : ℝ) < x := by
    exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) < x := by
    exact_mod_cast (show 1 < x by omega)
  have hVpos : (0 : ℝ) < V := zero_lt_one.trans_le hV
  have hlogV : 0 ≤ Real.log V := Real.log_nonneg hV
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
  have hlogFourLe : Real.log (4 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have hlogx : 1 < Real.log (x : ℝ) := by linarith
  have hlogStrict :
      Real.log (x : ℝ) * (1 + Real.log V) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    rw [Real.log_mul hxpos.ne' hVpos.ne']
    nlinarith [mul_pos (zero_lt_one.trans hlogx) (sub_pos.mpr hlogx),
      sq_nonneg (Real.log V)]
  by_cases hyzero : y = 0
  · subst y
    rw [vaughanTwistedSumTwo_eq_divisorLogSums]
    have hxle : (x : ℝ) ≤ (x : ℝ) * V := by nlinarith
    simpa [vaughanSecondTermIndices] using mul_pos hxpos
      (sq_pos_of_pos (Real.log_pos (hxone.trans_le hxle)))
  · have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
    have hyReal : (y : ℝ) ≤ x := by exact_mod_cast hyx
    have hypos : (0 : ℝ) < y := by
      exact_mod_cast (show 0 < y by omega)
    have hlogy : 0 ≤ Real.log (y : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hy)
    have hlogyx : Real.log (y : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hypos hyReal
    have hprefix :
        (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) ≤
          (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) := by
      have hylog :
          (y : ℝ) * Real.log (y : ℝ) ≤
            (x : ℝ) * Real.log (x : ℝ) :=
        mul_le_mul hyReal hlogyx hlogy (le_of_lt hxpos)
      exact mul_le_mul_of_nonneg_right hylog (by linarith)
    calc
      ‖vaughanTwistedSumTwo V y 1 chi‖ ≤
          (y : ℝ) * Real.log (y : ℝ) * (1 + Real.log V) :=
        norm_vaughanTwistedSumTwo_level_one_le_endpoint_mul_log_mul_one_add_log
          hV hy chi
      _ ≤ (x : ℝ) * Real.log (x : ℝ) * (1 + Real.log V) :=
        hprefix
      _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
        simpa only [mul_assoc] using mul_lt_mul_of_pos_left hlogStrict hxpos

theorem neg_vaughanTwistedSumThree_eq_allCoefficientPrefixSums
    (U V : ℝ) (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      ∑ t ∈ Finset.Icc 1 y,
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
  unfold vaughanTwistedSumThree
  change -(∑ n ∈ Finset.Icc 1 y,
      χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
        vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ)) = _
  rw [← Finset.sum_neg_distrib]
  calc
    (∑ n ∈ Finset.Icc 1 y,
        -(χ n * ((-∑ tr ∈ n.divisorsAntidiagonal,
          vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ))) =
        ∑ n ∈ Finset.Icc 1 y,
          ∑ tr ∈ n.divisorsAntidiagonal,
            χ n * ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Complex.ofReal_neg, Complex.ofReal_sum]
      simp only [mul_neg, neg_neg]
      rw [Finset.mul_sum]
    _ = ∑ n ∈ Finset.Ioc 0 y,
        ∑ tr ∈ n.divisorsAntidiagonal,
          χ (tr.1 * tr.2) *
            ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) := by
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
      apply Finset.sum_congr rfl
      intro n _hn
      apply Finset.sum_congr rfl
      intro tr htr
      rw [← (Nat.mem_divisorsAntidiagonal.mp htr).1]
      simp only [Nat.cast_mul]
    _ = ∑ tr ∈ positiveFactorPairs y,
        χ (tr.1 * tr.2) *
          ((vaughanThirdCoefficient U V tr.1 : ℝ) : ℂ) :=
      sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs
        (fun t r ↦
          χ (t * r) * ((vaughanThirdCoefficient U V t : ℝ) : ℂ))
    _ = ∑ t ∈ Finset.Icc 1 y,
        ∑ r ∈ Finset.Icc 1 (y / t),
          χ (t * r) *
            ((vaughanThirdCoefficient U V t : ℝ) : ℂ) :=
      Finset.sum_finset_product
        (positiveFactorPairs y) (Finset.Icc 1 y)
        (fun t ↦ Finset.Icc 1 (y / t)) mem_positiveFactorPairs_iff
    _ = ∑ t ∈ Finset.Icc 1 y,
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
      unfold dirichletCharacterIntervalSum
      apply Finset.sum_congr rfl
      intro t _ht
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [map_mul]
      ring

theorem neg_vaughanTwistedSumThree_eq_coefficientPrefixSums
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      ∑ t ∈ (Finset.Icc 1 y).filter
          (fun t : ℕ ↦ (t : ℝ) ≤ U * V),
        ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
          dirichletCharacterIntervalSum 1 (y / t) q χ := by
  rw [neg_vaughanTwistedSumThree_eq_allCoefficientPrefixSums]
  symm
  apply Finset.sum_filter_of_ne
  intro t _ht hterm
  by_contra htUV
  have hzero := vaughanThirdCoefficient_eq_zero_of_cutoffProduct_lt
    (zero_le_one.trans hU) (zero_le_one.trans hV) (lt_of_not_ge htUV)
  simp [hzero] at hterm

theorem neg_vaughanTwistedSumThree_eq_small_add_large
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    -vaughanTwistedSumThree U V y q χ =
      vaughanTwistedSumThreeSmall U V y q χ +
        vaughanTwistedSumThreeLarge U V y q χ := by
  let f : ℕ → ℂ := fun t ↦
    ((vaughanThirdCoefficient U V t : ℝ) : ℂ) * χ t *
      dirichletCharacterIntervalSum 1 (y / t) q χ
  have hUUV : U ≤ U * V := by
    calc
      U = U * 1 := (mul_one U).symm
      _ ≤ U * V := mul_le_mul_of_nonneg_left hV (zero_le_one.trans hU)
  have hunion :
      vaughanThirdSmallIndices U y ∪ vaughanThirdLargeIndices U V y =
        (Finset.Icc 1 y).filter (fun t : ℕ ↦ (t : ℝ) ≤ U * V) := by
    ext t
    simp only [vaughanThirdSmallIndices, vaughanThirdLargeIndices,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ht, htU⟩ | ⟨ht, _htU, htUV⟩)
      · exact ⟨ht, htU.trans hUUV⟩
      · exact ⟨ht, htUV⟩
    · rintro ⟨ht, htUV⟩
      by_cases htU : (t : ℝ) ≤ U
      · exact Or.inl ⟨ht, htU⟩
      · exact Or.inr ⟨ht, lt_of_not_ge htU, htUV⟩
  have hdisjoint :
      Disjoint (vaughanThirdSmallIndices U y)
        (vaughanThirdLargeIndices U V y) := by
    rw [Finset.disjoint_left]
    intro t htSmall htLarge
    exact (not_lt_of_ge (Finset.mem_filter.mp htSmall).2)
      (Finset.mem_filter.mp htLarge).2.1
  rw [neg_vaughanTwistedSumThree_eq_coefficientPrefixSums hU hV]
  change (∑ t ∈ (Finset.Icc 1 y).filter
      (fun t : ℕ ↦ (t : ℝ) ≤ U * V), f t) = _
  rw [← hunion, Finset.sum_union hdisjoint]
  rfl

theorem vaughanTwistedSumFour_eq_sum_positiveFactorPairs
    (U V : ℝ) (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFour U V y q chi =
      -∑ mk ∈ vaughanFourthPairIndices U V y,
        ((ArithmeticFunction.vonMangoldt mk.1 : ℝ) : ℂ) *
          ((vaughanFourthCoefficient V mk.2 : ℝ) : ℂ) *
          chi (mk.1 * mk.2) := by
  let f : ℕ → ℕ → ℂ := fun m k ↦
    if U < (m : ℝ) ∧ V < (k : ℝ) then
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k)
    else 0
  unfold vaughanTwistedSumFour
  calc
    (∑ n ∈ Finset.Icc 1 y,
        chi n *
          ((-∑ mk ∈ n.divisorsAntidiagonal.filter
              (fun mk : ℕ × ℕ ↦
                U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
              ArithmeticFunction.vonMangoldt mk.1 *
                ∑ d ∈ mk.2.divisors.filter
                  (fun d : ℕ ↦ (d : ℝ) ≤ V),
                  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ)) =
        -(∑ n ∈ Finset.Ioc 0 y,
          ∑ mk ∈ n.divisorsAntidiagonal, f mk.1 mk.2) := by
      rw [show Finset.Icc 1 y = Finset.Ioc 0 y by
        simpa using Finset.Icc_succ_left_eq_Ioc 0 y]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, neg_inj,
        Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mk hmk
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hmk).1
      by_cases hcut : U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)
      · simp only [if_pos hcut, f]
        rw [← hprod, Complex.ofReal_mul,
          show (∑ d ∈ mk.2.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
              (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) =
              vaughanFourthCoefficient V mk.2 by rfl]
        simp only [Nat.cast_mul, map_mul]
        ring
      · simp only [f, if_neg hcut]
        simp
    _ = -(∑ mk ∈ positiveFactorPairs y, f mk.1 mk.2) := by
      rw [sum_divisorsAntidiagonal_up_to_eq_sum_positiveFactorPairs f]
    _ = -∑ mk ∈ vaughanFourthPairIndices U V y,
        ((ArithmeticFunction.vonMangoldt mk.1 : ℝ) : ℂ) *
          ((vaughanFourthCoefficient V mk.2 : ℝ) : ℂ) *
          chi (mk.1 * mk.2) := by
      unfold vaughanFourthPairIndices
      rw [Finset.sum_filter]

theorem vaughanTwistedSumFour_eq_nestedFactorSum
    (U V : ℝ) (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    vaughanTwistedSumFour U V y q chi =
      -∑ m ∈ (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ)),
        ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
            ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k) := by
  rw [vaughanTwistedSumFour_eq_sum_positiveFactorPairs]
  apply congrArg Neg.neg
  let f : ℕ → ℕ → ℂ := fun m k ↦
    ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
      ((vaughanFourthCoefficient V k : ℝ) : ℂ) * chi (m * k)
  change (∑ mk ∈ vaughanFourthPairIndices U V y, f mk.1 mk.2) = _
  rw [vaughanFourthPairIndices, Finset.sum_filter]
  calc
    (∑ mk ∈ positiveFactorPairs y,
        if U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ) then f mk.1 mk.2 else 0) =
        ∑ m ∈ Finset.Icc 1 y,
          ∑ k ∈ Finset.Icc 1 (y / m),
            if U < (m : ℝ) ∧ V < (k : ℝ) then f m k else 0 :=
      Finset.sum_finset_product
        (positiveFactorPairs y) (Finset.Icc 1 y)
        (fun m ↦ Finset.Icc 1 (y / m)) mem_positiveFactorPairs_iff
    _ = ∑ m ∈ (Finset.Icc 1 y).filter (fun m : ℕ ↦ U < (m : ℝ)),
        ∑ k ∈ (Finset.Icc 1 (y / m)).filter (fun k : ℕ ↦ V < (k : ℝ)),
          f m k := by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _hm
      by_cases hmU : U < (m : ℝ)
      · simp only [ite_true, hmU, true_and]
      · simp only [ite_false, hmU, false_and, Finset.sum_const_zero]

noncomputable def vaughanTwistedSumFourEndpointMaximum
    (U V : ℝ) (x q : ℕ)
    (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumFour U V y q chi‖)
  else 0

noncomputable def vaughanSixthRoot (x : ℕ) : ℝ :=
  Real.rpow (x : ℝ) (1 / 6 : ℝ)

theorem vaughanSixthRoot_nonneg (x : ℕ) :
    0 ≤ vaughanSixthRoot x :=
  Real.rpow_nonneg (Nat.cast_nonneg x) _

theorem vaughanCubeRoot_pos {x : ℕ} (hx : 1 ≤ x) :
    0 < vaughanCubeRoot x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)

theorem vaughanSixthRoot_pos {x : ℕ} (hx : 1 ≤ x) :
    0 < vaughanSixthRoot x := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (Nat.zero_lt_of_lt hx)

theorem one_le_vaughanCubeRoot {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ vaughanCubeRoot x :=
  Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)

theorem one_le_vaughanSixthRoot {x : ℕ} (hx : 1 ≤ x) :
    1 ≤ vaughanSixthRoot x :=
  Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)

theorem vaughanSixthRoot_sq (x : ℕ) :
    vaughanSixthRoot x ^ 2 = vaughanCubeRoot x := by
  convert (Real.rpow_mul_natCast (Nat.cast_nonneg x) (1 / 6 : ℝ) 2).symm using 1 <;>
    norm_num [vaughanSixthRoot, vaughanCubeRoot]

theorem vaughanSixthRoot_cube (x : ℕ) :
    vaughanSixthRoot x ^ 3 = Real.sqrt (x : ℝ) := by
  convert (Real.rpow_mul_natCast (Nat.cast_nonneg x) (1 / 6 : ℝ) 3).symm using 1 <;>
    norm_num [vaughanSixthRoot, Real.sqrt_eq_rpow]

theorem vaughanSixthRoot_pow_six (x : ℕ) :
    vaughanSixthRoot x ^ 6 = (x : ℝ) := by
  unfold vaughanSixthRoot
  calc
    Real.rpow (x : ℝ) (1 / 6 : ℝ) ^ 6 =
        Real.rpow (Real.rpow (x : ℝ) (1 / 6 : ℝ)) (6 : ℝ) :=
      (Real.rpow_natCast _ 6).symm
    _ = Real.rpow (x : ℝ) ((1 / 6 : ℝ) * 6) :=
      (Real.rpow_mul (Nat.cast_nonneg x) (1 / 6 : ℝ) 6).symm
    _ = (x : ℝ) := by norm_num [Real.rpow_one]

theorem vaughanSixthRoot_pow_four (x : ℕ) :
    vaughanSixthRoot x ^ 4 = vaughanCubeRoot x ^ 2 := by
  rw [show vaughanSixthRoot x ^ 4 = (vaughanSixthRoot x ^ 2) ^ 2 by ring,
    vaughanSixthRoot_sq]

theorem vaughanSixthRoot_pow_five (x : ℕ) :
    vaughanSixthRoot x ^ 5 =
      Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
  rw [show vaughanSixthRoot x ^ 5 =
      vaughanSixthRoot x ^ 3 * vaughanSixthRoot x ^ 2 by ring,
    vaughanSixthRoot_cube, vaughanSixthRoot_sq]

theorem vaughanCubeRoot_cube (x : ℕ) :
    vaughanCubeRoot x ^ 3 = (x : ℝ) := by
  rw [← vaughanSixthRoot_sq]
  calc
    (vaughanSixthRoot x ^ 2) ^ 3 = vaughanSixthRoot x ^ 6 := by ring
    _ = (x : ℝ) := vaughanSixthRoot_pow_six x

theorem sqrt_natCast_le_vaughanCubeRoot_sq {x : ℕ} (hx : 1 ≤ x) :
    Real.sqrt (x : ℝ) ≤ vaughanCubeRoot x ^ 2 := by
  rw [← vaughanSixthRoot_cube, ← vaughanSixthRoot_pow_four]
  have hr := one_le_vaughanSixthRoot hx
  nlinarith [sq_nonneg (vaughanSixthRoot x),
    sq_nonneg (vaughanSixthRoot x - 1)]

theorem one_le_vaughanPrimitiveMeanHighCutoff
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    1 ≤ vaughanCubeRoot x ^ 2 / q := by
  have hcpos : 0 < vaughanCubeRoot x := vaughanCubeRoot_pos (by omega)
  have hqpos : 0 < q := hcpos.trans_le hq
  rw [le_div_iff₀ hqpos, one_mul]
  exact hqsqrt.trans (sqrt_natCast_le_vaughanCubeRoot_sq (by omega))

noncomputable def vaughanPrimitiveMeanPolynomial
    (x : ℕ) (q : ℝ) : ℝ :=
  4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
    6 * vaughanCubeRoot x ^ 2 * (q * Real.sqrt q) +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) * q

theorem vaughanPrimitiveMeanPolynomial_nonneg
    (x : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ vaughanPrimitiveMeanPolynomial x q := by
  have hc := vaughanCubeRoot_nonneg x
  unfold vaughanPrimitiveMeanPolynomial
  positivity

theorem vaughanPrimitiveMeanPolynomial_mono
    (x : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    vaughanPrimitiveMeanPolynomial x q ≤
      vaughanPrimitiveMeanPolynomial x r := by
  have hr : 0 ≤ r := hq.trans hqr
  have hsqrt : Real.sqrt q ≤ Real.sqrt r := Real.sqrt_le_sqrt hqr
  have hsq : q ^ 2 ≤ r ^ 2 := by nlinarith
  have hthreeHalves : q * Real.sqrt q ≤ r * Real.sqrt r :=
    mul_le_mul hqr hsqrt (Real.sqrt_nonneg q) hr
  have hc := vaughanCubeRoot_nonneg x
  unfold vaughanPrimitiveMeanPolynomial
  gcongr

noncomputable def vaughanPrimitiveMeanLogPower
    (x : ℕ) : ℝ :=
  Real.log (x : ℝ) ^ 3 * Real.sqrt (Real.log (x : ℝ))

theorem vaughanPrimitiveMeanLogPower_nonneg (x : ℕ) :
    0 ≤ vaughanPrimitiveMeanLogPower x := by
  unfold vaughanPrimitiveMeanLogPower
  positivity

theorem one_le_vaughanPrimitiveMeanLogPower
    {x : ℕ} (hx : 4 ≤ x) :
    1 ≤ vaughanPrimitiveMeanLogPower x := by
  have hlog := one_le_log_natCast hx
  unfold vaughanPrimitiveMeanLogPower
  have hsqrt : 1 ≤ Real.sqrt (Real.log (x : ℝ)) :=
    Real.one_le_sqrt.mpr hlog
  have hcube : 1 ≤ Real.log (x : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 3
  simpa only [one_mul] using
    mul_le_mul hcube hsqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)

noncomputable def vaughanFourthScaleLog (V : ℝ) (x : ℕ) : ℝ :=
  max 0 (Real.log (2 * (x : ℝ) / V))

theorem vaughanFourthScaleLog_nonneg (V : ℝ) (x : ℕ) :
    0 ≤ vaughanFourthScaleLog V x :=
  le_max_left _ _

theorem card_vaughanFourthDyadicExponents_le_scaleLog
    {U V : ℝ} (hV : 1 ≤ V) (x : ℕ) :
    ((vaughanFourthDyadicExponents U V x).card : ℝ) ≤
      vaughanFourthScaleLog V x / Real.log 2 := by
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hquotNonneg : 0 ≤ (x : ℝ) / V :=
    div_nonneg (Nat.cast_nonneg x) hVpos.le
  by_cases hfloorZero : ⌊(x : ℝ) / V⌋₊ = 0
  · have hempty : vaughanFourthDyadicExponents U V x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro alpha halpha
      rcases Finset.mem_filter.mp halpha with ⟨_halphaRange, halphaBounds⟩
      dsimp only at halphaBounds
      have hMfloor : 2 ^ alpha ≤ ⌊(x : ℝ) / V⌋₊ :=
        Nat.le_floor halphaBounds.2.le
      rw [hfloorZero] at hMfloor
      have hMpos : 0 < 2 ^ alpha := by positivity
      omega
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (vaughanFourthScaleLog_nonneg V x)
      (Real.log_pos (by norm_num)).le
  · have hfloorPos : 0 < ⌊(x : ℝ) / V⌋₊ :=
      Nat.pos_of_ne_zero hfloorZero
    have hfloorLe : ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) / V :=
      Nat.floor_le hquotNonneg
    have htwiceFloorLe :
        2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤ 2 * (x : ℝ) / V := by
      calc
        2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ) ≤
            2 * ((x : ℝ) / V) :=
          mul_le_mul_of_nonneg_left hfloorLe (by norm_num)
        _ = 2 * (x : ℝ) / V := by ring
    calc
      ((vaughanFourthDyadicExponents U V x).card : ℝ) ≤
          ((dyadicExponentRange ⌊(x : ℝ) / V⌋₊).card : ℝ) := by
        rw [vaughanFourthDyadicExponents]
        exact_mod_cast Finset.card_filter_le
          (dyadicExponentRange ⌊(x : ℝ) / V⌋₊) _
      _ ≤ Real.log (2 * ((⌊(x : ℝ) / V⌋₊ : ℕ) : ℝ)) /
          Real.log 2 :=
        card_dyadicExponentRange_le_log hfloorPos
      _ ≤ Real.log (2 * (x : ℝ) / V) / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        exact Real.log_le_log (by positivity) htwiceFloorLe
      _ ≤ vaughanFourthScaleLog V x / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        exact le_max_right _ _

noncomputable def vaughanPrimitiveMeanLowLogCoefficient : ℝ :=
  2 * (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) *
    (1 / 3 + 3 / (2 * Real.log 2))

noncomputable def vaughanPrimitiveMeanAlgebraicScale
    (U V : ℝ) (x : ℕ) (q : ℝ) : ℝ :=
  U * q ^ 2 +
    ((x : ℝ) + q ^ 2 * Real.sqrt q * V) +
    ((x : ℝ) + q ^ 2 * Real.sqrt q * U) +
    ((x : ℝ) + q * Real.sqrt ((x : ℝ) * U * V) +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ)) +
    ((x : ℝ) + q * (x : ℝ) / Real.sqrt V +
      Real.sqrt 2 * q * (x : ℝ) / Real.sqrt U +
      q ^ 2 * Real.sqrt (x : ℝ))

noncomputable def vaughanPrimitiveMeanLogScale
    (U V : ℝ) (x : ℕ) : ℝ :=
  max ((Real.log ((x : ℝ) * V)) ^ 2)
    (max ((Real.log ((x : ℝ) * U)) ^ 2)
      (max ((Real.log (2 * U * V)) ^ 2 * Real.log (4 * (x : ℝ)))
        (vaughanFourthScaleLog V x *
          Real.sqrt (vaughanFourthScaleLog V x) *
          Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)))))

theorem vaughanPrimitiveMeanLogScale_nonneg (U V : ℝ) (x : ℕ) :
    0 ≤ vaughanPrimitiveMeanLogScale U V x :=
  (sq_nonneg _).trans (le_max_left _ _)

theorem vaughanPrimitiveMeanLogScale_first_le (U V : ℝ) (x : ℕ) :
    Real.log ((x : ℝ) * V) ^ 2 ≤ vaughanPrimitiveMeanLogScale U V x :=
  le_max_left _ _

theorem vaughanPrimitiveMeanLogScale_second_le (U V : ℝ) (x : ℕ) :
    Real.log ((x : ℝ) * U) ^ 2 ≤ vaughanPrimitiveMeanLogScale U V x :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem vaughanPrimitiveMeanLogScale_third_le (U V : ℝ) (x : ℕ) :
    Real.log (2 * U * V) ^ 2 * Real.log (4 * (x : ℝ)) ≤
      vaughanPrimitiveMeanLogScale U V x :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem vaughanPrimitiveMeanLogScale_fourth_le (U V : ℝ) (x : ℕ) :
    vaughanFourthScaleLog V x * Real.sqrt (vaughanFourthScaleLog V x) *
        Real.log (Real.exp 3 * V) * Real.log (4 * (x : ℝ)) ≤
      vaughanPrimitiveMeanLogScale U V x :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem one_le_vaughanPrimitiveMeanLogScale
    {U V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hV : 1 ≤ V) :
    1 ≤ vaughanPrimitiveMeanLogScale U V x := by
  have hx0 : 0 ≤ (x : ℝ) := by positivity
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxV : (x : ℝ) ≤ (x : ℝ) * V := by
    calc
      (x : ℝ) = (x : ℝ) * 1 := by ring
      _ ≤ (x : ℝ) * V := mul_le_mul_of_nonneg_left hV hx0
  have hlog : 1 ≤ Real.log ((x : ℝ) * V) :=
    (one_le_log_natCast hx).trans (Real.log_le_log hxpos hxV)
  have hsq : 1 ≤ Real.log ((x : ℝ) * V) ^ 2 := by nlinarith
  exact hsq.trans (vaughanPrimitiveMeanLogScale_first_le U V x)

theorem sqrt_vaughanCubeRoot (x : ℕ) :
    Real.sqrt (vaughanCubeRoot x) = vaughanSixthRoot x := by
  rw [← vaughanSixthRoot_sq x]
  exact Real.sqrt_sq (vaughanSixthRoot_nonneg x)

theorem sqrt_natCast_mul_vaughanCubeRoot_sq (x : ℕ) :
    Real.sqrt ((x : ℝ) * vaughanCubeRoot x * vaughanCubeRoot x) =
      Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg x),
    Real.sqrt_mul_self (vaughanCubeRoot_nonneg x)]

theorem natCast_div_vaughanSixthRoot {x : ℕ} (hx : 1 ≤ x) :
    (x : ℝ) / vaughanSixthRoot x =
      Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
  rw [← vaughanSixthRoot_pow_five x,
    div_eq_iff (vaughanSixthRoot_pos hx).ne', ← pow_succ]
  exact (vaughanSixthRoot_pow_six x).symm

theorem sqrt_mul_mul_self
    {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    Real.sqrt (a * u * u) = Real.sqrt a * u := by
  rw [mul_assoc, Real.sqrt_mul ha, Real.sqrt_mul_self hu]

theorem vaughanPrimitiveMeanAlgebraicScale_low_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq0 : 0 ≤ q) (hq : q ≤ vaughanCubeRoot x) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x) (vaughanCubeRoot x) x q ≤
      4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
        3 * (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 +
        (2 + 2 * Real.sqrt 2) * q *
          (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
  have hx1 : 1 ≤ x := by omega
  have hc0 : 0 ≤ vaughanCubeRoot x := vaughanCubeRoot_nonneg x
  have hc1 : 1 ≤ vaughanCubeRoot x := one_le_vaughanCubeRoot hx1
  have hsqrtq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsqrtq_le_c : Real.sqrt q ≤ vaughanCubeRoot x := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hc0
    · have hc_le_sq : vaughanCubeRoot x ≤ vaughanCubeRoot x ^ 2 := by
        nlinarith
      exact hq.trans hc_le_sq
  have hq_le_sqrtq_mul_c :
      q ≤ Real.sqrt q * vaughanCubeRoot x := by
    calc
      q = Real.sqrt q * Real.sqrt q := by
        nlinarith [Real.sq_sqrt hq0]
      _ ≤ Real.sqrt q * vaughanCubeRoot x :=
        mul_le_mul_of_nonneg_left hsqrtq_le_c hsqrtq0
  have hfirst :
      vaughanCubeRoot x * q ^ 2 ≤
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    calc
      vaughanCubeRoot x * q ^ 2 =
          (q * vaughanCubeRoot x) * q := by ring
      _ ≤ (q * vaughanCubeRoot x) *
          (Real.sqrt q * vaughanCubeRoot x) :=
        mul_le_mul_of_nonneg_left hq_le_sqrtq_mul_c
          (mul_nonneg hq0 hc0)
      _ = (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by ring
  have hsecond :
      q ^ 2 * Real.sqrt q * vaughanCubeRoot x ≤
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    calc
      q ^ 2 * Real.sqrt q * vaughanCubeRoot x =
          (q * Real.sqrt q * vaughanCubeRoot x) * q := by ring
      _ ≤ (q * Real.sqrt q * vaughanCubeRoot x) *
          vaughanCubeRoot x :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (mul_nonneg hq0 hsqrtq0) hc0)
      _ = (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by ring
  have hcollect :
      vaughanPrimitiveMeanAlgebraicScale
          (vaughanCubeRoot x) (vaughanCubeRoot x) x q =
        4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
          vaughanCubeRoot x * q ^ 2 +
          2 * (q ^ 2 * Real.sqrt q * vaughanCubeRoot x) +
          (2 + 2 * Real.sqrt 2) * q *
            (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
    unfold vaughanPrimitiveMeanAlgebraicScale
    rw [sqrt_natCast_mul_vaughanCubeRoot_sq x, sqrt_vaughanCubeRoot x]
    simp only [mul_div_assoc]
    rw [natCast_div_vaughanSixthRoot hx1]
    ring
  rw [hcollect]
  nlinarith

theorem vaughanPrimitiveMeanAlgebraicScale_high_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x ^ 2 / q)
        (vaughanCubeRoot x ^ 2 / q) x q ≤
      4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
        (3 + 2 * Real.sqrt 2) * (q * Real.sqrt q) *
          vaughanCubeRoot x ^ 2 +
        2 * q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
  have hx1 : 1 ≤ x := by omega
  have hc0 : 0 ≤ vaughanCubeRoot x := vaughanCubeRoot_nonneg x
  have hcpos : 0 < vaughanCubeRoot x := vaughanCubeRoot_pos hx1
  have hqpos : 0 < q := hcpos.trans_le hq
  have hq0 : 0 ≤ q := hqpos.le
  have hsqrtqpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  have hU0 : 0 ≤ vaughanCubeRoot x ^ 2 / q := by positivity
  have hsqrtU :
      Real.sqrt (vaughanCubeRoot x ^ 2 / q) =
        vaughanCubeRoot x / Real.sqrt q := by
    rw [Real.sqrt_div (sq_nonneg (vaughanCubeRoot x)) q,
      Real.sqrt_sq hc0]
  have hUqSq :
      (vaughanCubeRoot x ^ 2 / q) * q ^ 2 =
        vaughanCubeRoot x ^ 2 * q := by
    field_simp [ne_of_gt hqpos]
  have hqSqSqrtU :
      q ^ 2 * Real.sqrt q * (vaughanCubeRoot x ^ 2 / q) =
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    field_simp [ne_of_gt hqpos]
  have hmixed :
      q * Real.sqrt ((x : ℝ) *
          (vaughanCubeRoot x ^ 2 / q) *
          (vaughanCubeRoot x ^ 2 / q)) =
        Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 := by
    rw [sqrt_mul_mul_self (Nat.cast_nonneg x) hU0]
    field_simp [ne_of_gt hqpos]
  have hplainDiv :
      q * (x : ℝ) /
          Real.sqrt (vaughanCubeRoot x ^ 2 / q) =
        (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    rw [hsqrtU, ← vaughanCubeRoot_cube x]
    field_simp [ne_of_gt hcpos, ne_of_gt hsqrtqpos]
  have hsqrtTwoDiv :
      Real.sqrt 2 * q * (x : ℝ) /
          Real.sqrt (vaughanCubeRoot x ^ 2 / q) =
        Real.sqrt 2 * (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    rw [hsqrtU, ← vaughanCubeRoot_cube x]
    field_simp [ne_of_gt hcpos, ne_of_gt hsqrtqpos]
  have hcollect :
      vaughanPrimitiveMeanAlgebraicScale
          (vaughanCubeRoot x ^ 2 / q)
          (vaughanCubeRoot x ^ 2 / q) x q =
        4 * (x : ℝ) + 2 * Real.sqrt (x : ℝ) * q ^ 2 +
          (3 + 2 * Real.sqrt 2) * (q * Real.sqrt q) *
            vaughanCubeRoot x ^ 2 +
          q * vaughanCubeRoot x ^ 2 +
          Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 := by
    unfold vaughanPrimitiveMeanAlgebraicScale
    rw [hUqSq, hqSqSqrtU, hmixed, hsqrtTwoDiv, hplainDiv]
    ring
  have hc_le_sqrt :
      vaughanCubeRoot x ≤ Real.sqrt (x : ℝ) :=
    hq.trans hqsqrt
  have hcSq_le :
      vaughanCubeRoot x ^ 2 ≤
        Real.sqrt (x : ℝ) * vaughanCubeRoot x := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hc_le_sqrt hc0
  have hlinearOne :
      q * vaughanCubeRoot x ^ 2 ≤
        q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) :=
    mul_le_mul_of_nonneg_left hcSq_le hq0
  have hlinearTwo :
      Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 ≤
        q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by
    calc
      Real.sqrt (x : ℝ) * vaughanCubeRoot x ^ 2 =
          (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
            vaughanCubeRoot x := by ring
      _ ≤ (Real.sqrt (x : ℝ) * vaughanCubeRoot x) * q :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (Real.sqrt_nonneg _) hc0)
      _ = q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) := by ring
  rw [hcollect]
  nlinarith

theorem two_add_two_sqrt_two_le_five :
    (2 : ℝ) + 2 * Real.sqrt 2 ≤ 5 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (2 : ℝ)]

theorem three_add_two_sqrt_two_le_six :
    (3 : ℝ) + 2 * Real.sqrt 2 ≤ 6 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_nonneg (2 : ℝ)]

theorem vaughanPrimitiveMeanAlgebraicScale_low_le_polynomial
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq0 : 0 ≤ q) (hq : q ≤ vaughanCubeRoot x) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x) (vaughanCubeRoot x) x q ≤
      vaughanPrimitiveMeanPolynomial x q := by
  have hbase := vaughanPrimitiveMeanAlgebraicScale_low_le hx hq0 hq
  have hthree : 0 ≤ (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    positivity
  have hlinear :
      0 ≤ q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) :=
    mul_nonneg hq0
      (mul_nonneg (Real.sqrt_nonneg _) (vaughanCubeRoot_nonneg x))
  have hthreeCoeff :
      3 * ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) ≤
        6 * ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) := by
    nlinarith
  have hlinearCoeff :
      (2 + 2 * Real.sqrt 2) *
          (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) ≤
        5 * (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) :=
    mul_le_mul_of_nonneg_right two_add_two_sqrt_two_le_five hlinear
  unfold vaughanPrimitiveMeanPolynomial
  nlinarith

theorem vaughanPrimitiveMeanAlgebraicScale_high_le_polynomial
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanAlgebraicScale
        (vaughanCubeRoot x ^ 2 / q)
        (vaughanCubeRoot x ^ 2 / q) x q ≤
      vaughanPrimitiveMeanPolynomial x q := by
  have hbase := vaughanPrimitiveMeanAlgebraicScale_high_le hx hq hqsqrt
  have hq0 : 0 ≤ q :=
    (vaughanCubeRoot_nonneg x).trans hq
  have hthree : 0 ≤ (q * Real.sqrt q) * vaughanCubeRoot x ^ 2 := by
    positivity
  have hlinear :
      0 ≤ q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) :=
    mul_nonneg hq0
      (mul_nonneg (Real.sqrt_nonneg _) (vaughanCubeRoot_nonneg x))
  have hthreeCoeff :
      (3 + 2 * Real.sqrt 2) *
          ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) ≤
        6 * ((q * Real.sqrt q) * vaughanCubeRoot x ^ 2) :=
    mul_le_mul_of_nonneg_right three_add_two_sqrt_two_le_six hthree
  have hlinearCoeff :
      2 * (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) ≤
        5 * (q * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) := by
    nlinarith
  unfold vaughanPrimitiveMeanPolynomial
  nlinarith

theorem log_two_le_half_log_natCast
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
  have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hx
  rw [Real.log_four_eq] at hlogFour
  linarith

theorem log_natCast_mul_vaughanCubeRoot_eq
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log ((x : ℝ) * vaughanCubeRoot x) =
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := vaughanCubeRoot_pos hx
  have hlogCube : Real.log (vaughanCubeRoot x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold vaughanCubeRoot
    exact Real.log_rpow hxpos _
  rw [Real.log_mul hxpos.ne' hcpos.ne', hlogCube]
  ring

theorem log_two_mul_vaughanCubeRoot_sq_eq
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log (2 * vaughanCubeRoot x * vaughanCubeRoot x) =
      Real.log 2 + (2 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := vaughanCubeRoot_pos hx
  have hlogCube : Real.log (vaughanCubeRoot x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold vaughanCubeRoot
    exact Real.log_rpow hxpos _
  rw [Real.log_mul (mul_ne_zero (by norm_num) hcpos.ne') hcpos.ne',
    Real.log_mul (by norm_num) hcpos.ne', hlogCube]
  ring

theorem log_two_mul_vaughanCubeRoot_sq_le
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (2 * vaughanCubeRoot x * vaughanCubeRoot x) ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) := by
  rw [log_two_mul_vaughanCubeRoot_sq_eq (by omega : 1 ≤ x)]
  linarith [log_two_le_half_log_natCast hx]

theorem log_exp_three_mul_vaughanCubeRoot_eq
    {x : ℕ} (hx : 1 ≤ x) :
    Real.log (Real.exp 3 * vaughanCubeRoot x) =
      3 + (1 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hcpos := vaughanCubeRoot_pos hx
  have hlogCube : Real.log (vaughanCubeRoot x) =
      (1 / 3 : ℝ) * Real.log (x : ℝ) := by
    unfold vaughanCubeRoot
    exact Real.log_rpow hxpos _
  rw [Real.log_mul (Real.exp_ne_zero 3) hcpos.ne', Real.log_exp,
    hlogCube]

theorem log_exp_three_mul_vaughanCubeRoot_le
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (Real.exp 3 * vaughanCubeRoot x) ≤
      (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio :
      1 ≤ Real.log (x : ℝ) / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hx
    rw [Real.log_four_eq] at hlogFour
    simpa only [one_mul] using hlogFour
  rw [log_exp_three_mul_vaughanCubeRoot_eq (by omega : 1 ≤ x)]
  have hthree : (3 : ℝ) ≤
      3 * (Real.log (x : ℝ) / (2 * Real.log 2)) := by
    nlinarith
  calc
    3 + (1 / 3 : ℝ) * Real.log (x : ℝ) ≤
        3 * (Real.log (x : ℝ) / (2 * Real.log 2)) +
          (1 / 3 : ℝ) * Real.log (x : ℝ) := by
      nlinarith [hthree]
    _ = (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) := by
      field_simp; ring

theorem log_four_mul_natCast_le
    {x : ℕ} (hx : 4 ≤ x) :
    Real.log (4 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  rw [Real.log_mul (by norm_num) hxpos.ne']
  have hlogFour : Real.log 4 ≤ Real.log (x : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hx
  linarith

theorem eleven_sixths_le_vaughan_log_coefficient_base :
    (11 / 6 : ℝ) ≤ 1 / 3 + 3 / (2 * Real.log 2) := by
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log 2 ≤ 1 :=
    (le_of_lt Real.log_two_lt_d9).trans (by norm_num)
  have hfrac : (3 / 2 : ℝ) ≤ 3 / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient :
    (11 / 3 : ℝ) ≤ vaughanPrimitiveMeanLowLogCoefficient := by
  unfold vaughanPrimitiveMeanLowLogCoefficient
  calc
    (11 / 3 : ℝ) = 2 * 1 * 1 * (11 / 6 : ℝ) := by ring
    _ ≤ 2 * (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) *
        (1 / 3 + 3 / (2 * Real.log 2)) := by
      gcongr
      · norm_num
      · exact Real.one_le_sqrt.mpr (by norm_num)
      · exact eleven_sixths_le_vaughan_log_coefficient_base

theorem sq_le_mul_cube_mul_sqrt_of_le_mul
    {ell z b C : ℝ} (hell : 1 ≤ ell) (hz0 : 0 ≤ z) (hb0 : 0 ≤ b)
    (hz : z ≤ b * ell) (hcoef : b ^ 2 ≤ C) :
    z ^ 2 ≤ C * (ell ^ 3 * Real.sqrt ell) := by
  have hsqrt : 1 ≤ Real.sqrt ell := Real.one_le_sqrt.mpr hell
  have htail : ell ^ 2 ≤ ell ^ 3 * Real.sqrt ell := by
    calc
      ell ^ 2 = ell ^ 2 * 1 := by ring
      _ ≤ ell ^ 2 * (ell * Real.sqrt ell) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ell)
        nlinarith
      _ = ell ^ 3 * Real.sqrt ell := by ring
  calc
    z ^ 2 ≤ (b * ell) ^ 2 :=
      (sq_le_sq₀ hz0 (mul_nonneg hb0 (zero_le_one.trans hell))).2 hz
    _ = b ^ 2 * ell ^ 2 := by ring
    _ ≤ C * ell ^ 2 :=
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg ell)
    _ ≤ C * (ell ^ 3 * Real.sqrt ell) :=
      mul_le_mul_of_nonneg_left htail ((sq_nonneg b).trans hcoef)

theorem sq_mul_le_mul_cube_mul_sqrt_of_le_mul
    {ell z b f C : ℝ} (hell : 1 ≤ ell) (hz0 : 0 ≤ z) (hb0 : 0 ≤ b)
    (hz : z ≤ b * ell) (hf0 : 0 ≤ f) (hf : f ≤ 2 * ell)
    (hcoef : 2 * b ^ 2 ≤ C) :
    z ^ 2 * f ≤ C * (ell ^ 3 * Real.sqrt ell) := by
  have hsqrt : 1 ≤ Real.sqrt ell := Real.one_le_sqrt.mpr hell
  have hzsq : z ^ 2 ≤ (b * ell) ^ 2 :=
    (sq_le_sq₀ hz0 (mul_nonneg hb0 (zero_le_one.trans hell))).2 hz
  calc
    z ^ 2 * f ≤ (b * ell) ^ 2 * (2 * ell) :=
      mul_le_mul hzsq hf hf0 (sq_nonneg _)
    _ = (2 * b ^ 2) * ell ^ 3 := by ring
    _ ≤ C * ell ^ 3 := by
      apply mul_le_mul_of_nonneg_right hcoef
      positivity
    _ ≤ C * (ell ^ 3 * Real.sqrt ell) := by
      apply mul_le_mul_of_nonneg_left _ ((mul_nonneg (by norm_num) (sq_nonneg b)).trans hcoef)
      calc
        ell ^ 3 = ell ^ 3 * 1 := by ring
        _ ≤ ell ^ 3 * Real.sqrt ell :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)

theorem mul_sqrt_mul_mul_le_log_envelope
    {ell scale b e D f : ℝ} (hell : 1 ≤ ell)
    (_hscale0 : 0 ≤ scale) (hscale : scale ≤ b * ell)
    (hb0 : 0 ≤ b) (he0 : 0 ≤ e) (he : e ≤ D * ell)
    (hD0 : 0 ≤ D) (hf0 : 0 ≤ f) (hf : f ≤ 2 * ell) :
    scale * Real.sqrt scale * e * f ≤
      (2 * b * Real.sqrt b * D) * (ell ^ 3 * Real.sqrt ell) := by
  have hell0 : 0 ≤ ell := zero_le_one.trans hell
  have hsqrt : Real.sqrt scale ≤ Real.sqrt (b * ell) :=
    Real.sqrt_le_sqrt hscale
  calc
    scale * Real.sqrt scale * e * f ≤
        (b * ell) * Real.sqrt (b * ell) * (D * ell) * (2 * ell) := by
      gcongr
    _ = (2 * b * Real.sqrt b * D) * (ell ^ 3 * Real.sqrt ell) := by
      rw [Real.sqrt_mul hb0]
      ring

theorem vaughanFourthScaleLog_low_le
    {x : ℕ} (hx : 4 ≤ x) :
    vaughanFourthScaleLog (vaughanCubeRoot x) x ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) := by
  have hcpos := vaughanCubeRoot_pos (by omega : 1 ≤ x)
  have harg :
      2 * (x : ℝ) / vaughanCubeRoot x =
        2 * vaughanCubeRoot x * vaughanCubeRoot x := by
    rw [← vaughanCubeRoot_cube x]
    field_simp [hcpos.ne']
  have hraw0 : 0 ≤ Real.log (2 * (x : ℝ) / vaughanCubeRoot x) := by
    rw [harg]
    apply Real.log_nonneg
    nlinarith [one_le_vaughanCubeRoot (by omega : 1 ≤ x),
      sq_nonneg (vaughanCubeRoot x)]
  rw [vaughanFourthScaleLog, max_eq_right hraw0, harg]
  exact log_two_mul_vaughanCubeRoot_sq_le hx

theorem vaughanPrimitiveMeanLogScale_low_le
    {x : ℕ} (hx : 4 ≤ x) :
    vaughanPrimitiveMeanLogScale
        (vaughanCubeRoot x) (vaughanCubeRoot x) x ≤
      vaughanPrimitiveMeanLowLogCoefficient *
        vaughanPrimitiveMeanLogPower x := by
  have hxone : 1 ≤ x := by omega
  have hell := one_le_log_natCast hx
  have hcpos := vaughanCubeRoot_pos hxone
  have hfirst0 : 0 ≤ Real.log ((x : ℝ) * vaughanCubeRoot x) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hxone) (one_le_vaughanCubeRoot hxone))
  have hfirst : Real.log ((x : ℝ) * vaughanCubeRoot x) ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
    rw [log_natCast_mul_vaughanCubeRoot_eq hxone]
  have hthird0 :
      0 ≤ Real.log (2 * vaughanCubeRoot x * vaughanCubeRoot x) := by
    apply Real.log_nonneg
    nlinarith [one_le_vaughanCubeRoot hxone,
      sq_nonneg (vaughanCubeRoot x)]
  have hthird := log_two_mul_vaughanCubeRoot_sq_le hx
  have hfourLog0 : 0 ≤ Real.log (4 * (x : ℝ)) := by
    apply Real.log_nonneg
    have hxReal : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxone
    nlinarith
  have hfourLog := log_four_mul_natCast_le hx
  have hExp0 : 0 ≤ Real.log (Real.exp 3 * vaughanCubeRoot x) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
      (one_le_vaughanCubeRoot hxone)
  have hExp := log_exp_three_mul_vaughanCubeRoot_le hx
  have hbase0 : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hlowFirst : (4 / 3 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanLowLogCoefficient := by
    exact (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 11 / 3).trans
      eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient
  have hlowThird : 2 * (7 / 6 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanLowLogCoefficient := by
    exact (by norm_num : 2 * (7 / 6 : ℝ) ^ 2 ≤ 11 / 3).trans
      eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient
  unfold vaughanPrimitiveMeanLogScale
  apply max_le
  · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hlowFirst
  · apply max_le
    · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hlowFirst
    · apply max_le
      · exact sq_mul_le_mul_cube_mul_sqrt_of_le_mul hell hthird0 (by norm_num) hthird hfourLog0
          hfourLog hlowThird
      · unfold vaughanPrimitiveMeanLowLogCoefficient
        exact mul_sqrt_mul_mul_le_log_envelope hell
          (vaughanFourthScaleLog_nonneg (vaughanCubeRoot x) x)
          (vaughanFourthScaleLog_low_le hx) (by norm_num) hExp0 hExp hbase0
          hfourLog0 hfourLog

theorem vaughanPrimitiveMeanLowLogCoefficient_le_high :
    vaughanPrimitiveMeanLowLogCoefficient ≤
      vaughanPrimitiveMeanHighLogCoefficient := by
  unfold vaughanPrimitiveMeanLowLogCoefficient
    vaughanPrimitiveMeanHighLogCoefficient
  have hab : (7 / 6 : ℝ) ≤ 4 / 3 := by norm_num
  have hsqrt : Real.sqrt (7 / 6 : ℝ) ≤ Real.sqrt (4 / 3 : ℝ) :=
    Real.sqrt_le_sqrt hab
  have hD : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hproduct :
      (7 / 6 : ℝ) * Real.sqrt (7 / 6 : ℝ) ≤
        (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) :=
    mul_le_mul hab hsqrt (Real.sqrt_nonneg _) (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hD
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hproduct (by norm_num : (0 : ℝ) ≤ 2)

theorem vaughanCubeRoot_sq_div_pos
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q) :
    0 < vaughanCubeRoot x ^ 2 / q := by
  have hcpos := vaughanCubeRoot_pos (by omega : 1 ≤ x)
  have hqpos : 0 < q := hcpos.trans_le hq
  positivity

theorem vaughanCubeRoot_sq_div_le_vaughanCubeRoot
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q) :
    vaughanCubeRoot x ^ 2 / q ≤ vaughanCubeRoot x := by
  have hcpos := vaughanCubeRoot_pos (by omega : 1 ≤ x)
  have hqpos : 0 < q := hcpos.trans_le hq
  rw [div_le_iff₀ hqpos]
  nlinarith

theorem vaughanFourthScaleLog_high_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanFourthScaleLog (vaughanCubeRoot x ^ 2 / q) x ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) := by
  have hxone : 1 ≤ x := by omega
  have hcpos := vaughanCubeRoot_pos hxone
  have hqpos : 0 < q := hcpos.trans_le hq
  have hcutpos := vaughanCubeRoot_sq_div_pos hx hq
  have hsqrtTwo : 2 ≤ Real.sqrt (x : ℝ) := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hx)
  have htwoQ : 2 * q ≤ (x : ℝ) := by
    have hsqrtSq := Real.sq_sqrt (show 0 ≤ (x : ℝ) by positivity)
    nlinarith
  have hargEq :
      2 * (x : ℝ) / (vaughanCubeRoot x ^ 2 / q) =
        2 * vaughanCubeRoot x * q := by
    rw [← vaughanCubeRoot_cube x]
    field_simp [hcpos.ne', hqpos.ne']
  have hargLe :
      2 * (x : ℝ) / (vaughanCubeRoot x ^ 2 / q) ≤
        (x : ℝ) * vaughanCubeRoot x := by
    rw [hargEq]
    calc
      2 * vaughanCubeRoot x * q = vaughanCubeRoot x * (2 * q) := by ring
      _ ≤ vaughanCubeRoot x * (x : ℝ) :=
        mul_le_mul_of_nonneg_left htwoQ hcpos.le
      _ = (x : ℝ) * vaughanCubeRoot x := by ring
  have hraw0 :
      0 ≤ Real.log (2 * (x : ℝ) /
        (vaughanCubeRoot x ^ 2 / q)) := by
    rw [hargEq]
    apply Real.log_nonneg
    nlinarith [one_le_vaughanCubeRoot hxone]
  rw [vaughanFourthScaleLog, max_eq_right hraw0]
  exact (Real.log_le_log (by positivity) hargLe).trans_eq
    (log_natCast_mul_vaughanCubeRoot_eq hxone)

theorem vaughanPrimitiveMeanLogScale_high_le
    {x : ℕ} {q : ℝ} (hx : 4 ≤ x)
    (hq : vaughanCubeRoot x ≤ q)
    (hqsqrt : q ≤ Real.sqrt (x : ℝ)) :
    vaughanPrimitiveMeanLogScale
        (vaughanCubeRoot x ^ 2 / q)
        (vaughanCubeRoot x ^ 2 / q) x ≤
      vaughanPrimitiveMeanHighLogCoefficient *
        vaughanPrimitiveMeanLogPower x := by
  have hxone : 1 ≤ x := by omega
  have hcpos := vaughanCubeRoot_pos hxone
  have hqpos : 0 < q := hcpos.trans_le hq
  let U := vaughanCubeRoot x ^ 2 / q
  have hUpos : 0 < U := vaughanCubeRoot_sq_div_pos hx hq
  have hUone : 1 ≤ U :=
    one_le_vaughanPrimitiveMeanHighCutoff hx hq hqsqrt
  have hUle : U ≤ vaughanCubeRoot x := vaughanCubeRoot_sq_div_le_vaughanCubeRoot hx hq
  have hell := one_le_log_natCast hx
  have hxpos : 0 < (x : ℝ) := by positivity
  have hfirstArg : (x : ℝ) * U ≤ (x : ℝ) * vaughanCubeRoot x :=
    mul_le_mul_of_nonneg_left hUle (by positivity)
  have hfirst0 : 0 ≤ Real.log ((x : ℝ) * U) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hxone)
      hUone
  have hfirst : Real.log ((x : ℝ) * U) ≤
      (4 / 3 : ℝ) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hfirstArg).trans_eq
      (log_natCast_mul_vaughanCubeRoot_eq hxone)
  have hthirdArg : 2 * U * U ≤
      2 * vaughanCubeRoot x * vaughanCubeRoot x := by
    nlinarith [hUpos.le, hcpos.le]
  have hthird0 : 0 ≤ Real.log (2 * U * U) := by
    apply Real.log_nonneg
    nlinarith [hUone]
  have hthird : Real.log (2 * U * U) ≤
      (7 / 6 : ℝ) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hthirdArg).trans
      (log_two_mul_vaughanCubeRoot_sq_le hx)
  have hfourLog0 : 0 ≤ Real.log (4 * (x : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxone
      nlinarith)
  have hfourLog := log_four_mul_natCast_le hx
  have hExpArg : Real.exp 3 * U ≤
      Real.exp 3 * vaughanCubeRoot x :=
    mul_le_mul_of_nonneg_left hUle (Real.exp_pos 3).le
  have hExp0 : 0 ≤ Real.log (Real.exp 3 * U) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by norm_num)) hUone
  have hExp : Real.log (Real.exp 3 * U) ≤
      (1 / 3 + 3 / (2 * Real.log 2)) * Real.log (x : ℝ) :=
    (Real.log_le_log (by positivity) hExpArg).trans
      (log_exp_three_mul_vaughanCubeRoot_le hx)
  have hbase0 : 0 ≤ 1 / 3 + 3 / (2 * Real.log 2) := by positivity
  have hhighFirst : (4 / 3 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanHighLogCoefficient :=
    (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 11 / 3).trans
      (eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient.trans
        vaughanPrimitiveMeanLowLogCoefficient_le_high)
  have hhighThird : 2 * (7 / 6 : ℝ) ^ 2 ≤
      vaughanPrimitiveMeanHighLogCoefficient :=
    (by norm_num : 2 * (7 / 6 : ℝ) ^ 2 ≤ 11 / 3).trans
      (eleven_thirds_le_vaughanPrimitiveMeanLowLogCoefficient.trans
        vaughanPrimitiveMeanLowLogCoefficient_le_high)
  change vaughanPrimitiveMeanLogScale U U x ≤ _
  unfold vaughanPrimitiveMeanLogScale
  apply max_le
  · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hhighFirst
  · apply max_le
    · exact sq_le_mul_cube_mul_sqrt_of_le_mul hell hfirst0 (by norm_num) hfirst hhighFirst
    · apply max_le
      · exact sq_mul_le_mul_cube_mul_sqrt_of_le_mul hell hthird0 (by norm_num) hthird hfourLog0
          hfourLog hhighThird
      · unfold vaughanPrimitiveMeanHighLogCoefficient
        exact mul_sqrt_mul_mul_le_log_envelope hell
          (vaughanFourthScaleLog_nonneg U x)
          (vaughanFourthScaleLog_high_le hx hq hqsqrt) (by norm_num)
          hExp0 hExp hbase0 hfourLog0 hfourLog

theorem one_le_vaughanPrimitiveMeanHighLogCoefficient :
    1 ≤ vaughanPrimitiveMeanHighLogCoefficient := by
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoLe : Real.log 2 ≤ 1 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have hfrac : (1 : ℝ) ≤ 3 / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hD : (1 : ℝ) ≤ 1 / 3 + 3 / (2 * Real.log 2) := by
    linarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (4 / 3 : ℝ) :=
    Real.one_le_sqrt.mpr (by norm_num)
  unfold vaughanPrimitiveMeanHighLogCoefficient
  calc
    (1 : ℝ) ≤ 2 * 1 * 1 * 1 := by norm_num
    _ ≤ 2 * (4 / 3 : ℝ) * Real.sqrt (4 / 3 : ℝ) *
        (1 / 3 + 3 / (2 * Real.log 2)) := by
      gcongr
      norm_num

theorem natCast_le_vaughanPrimitiveMeanPolynomial
    (x : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (x : ℝ) ≤ vaughanPrimitiveMeanPolynomial x q := by
  have hc0 : 0 ≤ vaughanCubeRoot x := vaughanCubeRoot_nonneg x
  have hsecond : 0 ≤ 2 * Real.sqrt (x : ℝ) * q ^ 2 := by positivity
  have hthird :
      0 ≤ 6 * vaughanCubeRoot x ^ 2 * (q * Real.sqrt q) := by
    positivity
  have hfourth :
      0 ≤ 5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) * q := by
    positivity
  unfold vaughanPrimitiveMeanPolynomial
  have hx0 : 0 ≤ (x : ℝ) := by positivity
  linarith

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped Interval

noncomputable def vaughanPrimitiveMeanAbelSharpPolynomial
    (x : ℕ) (Q1 Q : ℝ) : ℝ :=
  4 * (x : ℝ) / Q1 +
    4 * Real.sqrt (x : ℝ) * Q -
    2 * Real.sqrt (x : ℝ) * Q1 +
    18 * vaughanCubeRoot x ^ 2 * Real.sqrt Q -
    12 * vaughanCubeRoot x ^ 2 * Real.sqrt Q1 +
    5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
      (1 + Real.log (Q / Q1))

theorem zero_notMem_uIcc {Q1 Q : ℝ}
    (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (0 : ℝ) ∉ [[Q1, Q]] := by
  rw [Set.uIcc_of_le hQ]
  intro hzero
  linarith [hzero.1]

theorem vaughanPrimitiveMeanPolynomial_div_sq_eq
    (x : ℕ) {t : ℝ} (ht : 0 < t) :
    vaughanPrimitiveMeanPolynomial x t / t ^ 2 =
      (4 * (x : ℝ)) * t ^ (-2 : ℝ) +
        2 * Real.sqrt (x : ℝ) +
        (6 * vaughanCubeRoot x ^ 2) * t ^ (-(1 / 2) : ℝ) +
        (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) * t⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht.le,
    Real.rpow_two, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  unfold vaughanPrimitiveMeanPolynomial
  have htne : t ≠ 0 := ne_of_gt ht
  have hsqrtne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  field_simp
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

theorem vaughanPrimitiveMeanPolynomial_div_sq_intervalIntegrable
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    IntervalIntegrable
      (fun t ↦ vaughanPrimitiveMeanPolynomial x t / t ^ 2)
      volume Q1 Q := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
  · unfold vaughanPrimitiveMeanPolynomial
    fun_prop
  · fun_prop
  · intro t ht
    rw [Set.uIcc_of_le hQ] at ht
    have htpos : 0 < t := zero_lt_one.trans_le (hQ1.trans ht.1)
    exact pow_ne_zero 2 htpos.ne'

theorem integral_vaughanPrimitiveMeanPolynomial_div_sq
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (∫ t in Set.Ioc Q1 Q,
      vaughanPrimitiveMeanPolynomial x t / t ^ 2) =
      4 * (x : ℝ) * (Q1⁻¹ - Q⁻¹) +
      2 * Real.sqrt (x : ℝ) * (Q - Q1) +
      12 * vaughanCubeRoot x ^ 2 *
        (Real.sqrt Q - Real.sqrt Q1) +
      5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
        Real.log (Q / Q1) := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  have hzero : (0 : ℝ) ∉ [[Q1, Q]] := zero_notMem_uIcc hQ1 hQ
  have hnegTwo : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have hnegHalf :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume Q1 Q :=
    intervalIntegral.intervalIntegrable_inv
      (fun t ht ↦ ne_of_mem_of_not_mem ht hzero) continuousOn_id
  have hfirst := hnegTwo.const_mul (4 * (x : ℝ))
  have hsecond : IntervalIntegrable
      (fun _ : ℝ ↦ 2 * Real.sqrt (x : ℝ)) volume Q1 Q :=
    intervalIntegrable_const
  have hthird := hnegHalf.const_mul (6 * vaughanCubeRoot x ^ 2)
  have hfourth := hinv.const_mul
    (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x))
  have hnegTwoIntegral :
      (∫ t : ℝ in Q1..Q, t ^ (-2 : ℝ)) = Q1⁻¹ - Q⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
    norm_num [Real.rpow_neg_one]
    ring
  have hnegHalfIntegral :
      (∫ t : ℝ in Q1..Q, t ^ (-(1 / 2) : ℝ)) =
        2 * (Real.sqrt Q - Real.sqrt Q1) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [← intervalIntegral.integral_of_le hQ]
  calc
    (∫ t : ℝ in Q1..Q,
        vaughanPrimitiveMeanPolynomial x t / t ^ 2) =
        ∫ t : ℝ in Q1..Q,
          (4 * (x : ℝ)) * t ^ (-2 : ℝ) +
            2 * Real.sqrt (x : ℝ) +
            (6 * vaughanCubeRoot x ^ 2) * t ^ (-(1 / 2) : ℝ) +
            (5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x)) * t⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hQ] at ht
      exact vaughanPrimitiveMeanPolynomial_div_sq_eq x
        (zero_lt_one.trans_le (hQ1.trans ht.1))
    _ = 4 * (x : ℝ) * (Q1⁻¹ - Q⁻¹) +
        2 * Real.sqrt (x : ℝ) * (Q - Q1) +
        12 * vaughanCubeRoot x ^ 2 *
          (Real.sqrt Q - Real.sqrt Q1) +
        5 * (Real.sqrt (x : ℝ) * vaughanCubeRoot x) *
          Real.log (Q / Q1) := by
      rw [intervalIntegral.integral_add ((hfirst.add hsecond).add hthird) hfourth,
        intervalIntegral.integral_add (hfirst.add hsecond) hthird,
        intervalIntegral.integral_add hfirst hsecond]
      simp only [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, hnegTwoIntegral, hnegHalfIntegral,
        integral_inv_of_pos hQ1pos hQpos, smul_eq_mul]
      ring

theorem inv_mul_polynomial_add_integral_eq_abelSharp
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    Q⁻¹ * vaughanPrimitiveMeanPolynomial x Q +
        ∫ t in Set.Ioc Q1 Q,
          vaughanPrimitiveMeanPolynomial x t / t ^ 2 =
      vaughanPrimitiveMeanAbelSharpPolynomial x Q1 Q := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  rw [integral_vaughanPrimitiveMeanPolynomial_div_sq x hQ1 hQ]
  unfold vaughanPrimitiveMeanPolynomial
    vaughanPrimitiveMeanAbelSharpPolynomial
  field_simp [hQ1pos.ne', hQpos.ne']
  ring

theorem abelEnvelope_log_eq
    {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    Real.log (Real.exp 1 * Q / Q1) = 1 + Real.log (Q / Q1) := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have hQpos : 0 < Q := hQ1pos.trans_le hQ
  rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero 1) hQpos.ne') hQ1pos.ne',
    Real.log_mul (Real.exp_ne_zero 1) hQpos.ne', Real.log_exp,
    Real.log_div hQpos.ne' hQ1pos.ne']
  ring

theorem vaughanPrimitiveMeanAbelSharpPolynomial_le_envelope
    (x : ℕ) {Q1 Q : ℝ} (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    vaughanPrimitiveMeanAbelSharpPolynomial x Q1 Q ≤
      vaughanPrimitiveMeanAbelEnvelope x Q1 Q := by
  have hQ10 : 0 ≤ Q1 := zero_le_one.trans hQ1
  have hlowerSqrt :
      0 ≤ 2 * Real.sqrt (x : ℝ) * Q1 := by positivity
  have hlowerCube :
      0 ≤ 12 * vaughanCubeRoot x ^ 2 * Real.sqrt Q1 := by positivity
  unfold vaughanPrimitiveMeanAbelSharpPolynomial
    vaughanPrimitiveMeanAbelEnvelope
  rw [abelEnvelope_log_eq hQ1 hQ]
  linarith

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem four_mul_one_add_log_natDiv_lt_five_mul_log
    {x Q d : ℕ} (hx : 4 ≤ x) (hd : 0 < d) (hdQ : d ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    4 * (1 + Real.log ((Q / d : ℕ) : ℝ)) <
      5 * Real.log (x : ℝ) := by
  apply four_mul_one_add_log_lt_five_mul_log_of_le_sqrt hx
    (Nat.div_pos hdQ hd)
  have hdivQ : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast Nat.div_le_self Q d
  exact hdivQ.trans hQsqrt

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
attribute [local instance] PrimeGap186.realCutoffDecidableForMeanNormalization

noncomputable def primitiveRawMeanValueWeight (x q : ℕ) : ℝ :=
  ((q : ℝ) / (q.totient : ℝ)) *
    ∑ ψ : primitiveCharacters q,
      primitiveRawEndpointMaximum x q ψ

theorem primitiveRawMeanValueWeight_zero (x : ℕ) :
    primitiveRawMeanValueWeight x 0 = 0 := by
  simp [primitiveRawMeanValueWeight]

theorem primitiveRawMeanValueWeight_nonneg (x q : ℕ) :
    0 ≤ primitiveRawMeanValueWeight x q := by
  unfold primitiveRawMeanValueWeight
  apply mul_nonneg
  · positivity
  · exact sum_primitiveRawEndpointMaximum_nonneg x q

theorem inv_totient_mul_sum_primitiveRawEndpointMaximum_eq_meanValueWeight_div
    {x q : ℕ} (hq : 0 < q) :
    (q.totient : ℝ)⁻¹ *
        (∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) =
      primitiveRawMeanValueWeight x q / (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have hphi0 : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  unfold primitiveRawMeanValueWeight
  field_simp

theorem sum_interval_invTotient_primitiveRaw_eq_meanValueWeight_div
    (x Q : ℕ) (Q1 : ℝ) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
      (q.totient : ℝ)⁻¹ *
        ∑ ψ : primitiveCharacters q,
          primitiveRawEndpointMaximum x q ψ) =
      ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
        primitiveRawMeanValueWeight x q / (q : ℝ) := by
  apply Finset.sum_congr rfl
  intro q hqmem
  have hqpos : 0 < q :=
    (Nat.zero_le ⌊Q1⌋₊).trans_lt (Finset.mem_Ioc.mp hqmem).1
  exact inv_totient_mul_sum_primitiveRawEndpointMaximum_eq_meanValueWeight_div
    hqpos

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

noncomputable def primitiveRawMeanValueCumulative (x : ℕ) (t : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 0 ⌊t⌋₊, primitiveRawMeanValueWeight x q

theorem primitiveRawMeanValueCumulative_nonneg (x : ℕ) (t : ℝ) :
    0 ≤ primitiveRawMeanValueCumulative x t := by
  unfold primitiveRawMeanValueCumulative
  exact Finset.sum_nonneg fun q _ ↦ primitiveRawMeanValueWeight_nonneg x q

theorem primitiveRawMeanValueCumulative_nat (x Q : ℕ) :
    primitiveRawMeanValueCumulative x (Q : ℝ) =
      ∑ q ∈ Finset.Icc 0 Q, primitiveRawMeanValueWeight x q := by
  simp [primitiveRawMeanValueCumulative]

theorem sum_meanValueWeight_div_eq_rawPrimitiveAbel
    (x : ℕ) (Q1 Q : ℝ) (hQ1 : 1 ≤ Q1) (hQ : Q1 ≤ Q) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
      primitiveRawMeanValueWeight x q / (q : ℝ)) =
      Q⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 Q,
            primitiveRawMeanValueCumulative x t / t ^ 2 := by
  have hQ1pos : 0 < Q1 := zero_lt_one.trans_le hQ1
  have habel := sum_mul_eq_sub_sub_integral_mul
    (f := fun t : ℝ ↦ t⁻¹)
    (fun q ↦ primitiveRawMeanValueWeight x q)
    hQ1pos.le hQ
    (fun t ht ↦ differentiableAt_inv (ne_of_gt (hQ1pos.trans_le ht.1)))
    (by
      rw [show deriv (fun t : ℝ ↦ t⁻¹) = fun t ↦ -(t ^ 2)⁻¹ by
        funext t
        exact deriv_inv]
      exact (((continuousOn_id.pow 2).inv₀ (fun t ht ↦ by
        have htpos : 0 < t := hQ1pos.trans_le ht.1
        exact pow_ne_zero 2 htpos.ne')).neg).integrableOn_Icc)
  have habel' :
      (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          (q : ℝ)⁻¹ * primitiveRawMeanValueWeight x q) =
        Q⁻¹ * primitiveRawMeanValueCumulative x Q -
          Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 -
            ∫ t in Set.Ioc Q1 Q,
              deriv (fun y : ℝ ↦ y⁻¹) t *
                primitiveRawMeanValueCumulative x t := by
    simpa [primitiveRawMeanValueCumulative] using habel
  have hleft :
      (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          primitiveRawMeanValueWeight x q / (q : ℝ)) =
        ∑ q ∈ Finset.Ioc ⌊Q1⌋₊ ⌊Q⌋₊,
          (q : ℝ)⁻¹ * primitiveRawMeanValueWeight x q := by
    apply Finset.sum_congr rfl
    intro q _
    rw [div_eq_mul_inv, mul_comm]
  have hintegrand :
      (fun t : ℝ ↦
          deriv (fun y : ℝ ↦ y⁻¹) t *
            primitiveRawMeanValueCumulative x t) =
        fun t ↦ -(primitiveRawMeanValueCumulative x t / t ^ 2) := by
    funext t
    rw [deriv_inv]
    ring
  rw [hleft, habel', hintegrand, MeasureTheory.integral_neg]
  ring

theorem sum_meanValueWeight_div_eq_rawPrimitiveAbel_natUpper
    (x Q : ℕ) (Q1 : ℝ) (hQ1 : 1 ≤ Q1)
    (hQ : Q1 ≤ (Q : ℝ)) :
    (∑ q ∈ Finset.Ioc ⌊Q1⌋₊ Q,
      primitiveRawMeanValueWeight x q / (q : ℝ)) =
      (Q : ℝ)⁻¹ * primitiveRawMeanValueCumulative x Q -
        Q1⁻¹ * primitiveRawMeanValueCumulative x Q1 +
          ∫ t in Set.Ioc Q1 (Q : ℝ),
            primitiveRawMeanValueCumulative x t / t ^ 2 := by
  simpa only [Nat.floor_natCast] using
    sum_meanValueWeight_div_eq_rawPrimitiveAbel
      x Q1 (Q : ℝ) hQ1 hQ

theorem five_log_mul_vaughanPrimitiveMeanLogPower (x : ℕ) :
    (5 * Real.log (x : ℝ)) *
        vaughanPrimitiveMeanLogPower x =
      5 * vaughanProgressionMeanLogPower x := by
  unfold vaughanPrimitiveMeanLogPower
    vaughanProgressionMeanLogPower
  ring

theorem largeConductorCenteredMass_eq_sum_multipliers
    (x Q R : ℕ) (hR : 1 ≤ R) :
    largeConductorCenteredMass x Q R =
      ∑ d ∈ Finset.Ioc R Q,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ := by
  classical
  unfold largeConductorCenteredMass
  let S : Finset (ℕ × ℕ) :=
    (positiveFactorPairs Q).filter (fun p ↦ p.1 ≠ 1 ∧ R < p.1)
  let T : Finset ((d : ℕ) × ℕ) :=
    Finset.sigma (Finset.Ioc R Q) (fun d ↦ Finset.Ioc 0 (Q / d))
  let F : ℕ × ℕ → ℝ := fun p ↦
    ((p.1 * p.2).totient : ℝ)⁻¹ *
      ∑ ψ : primitiveCharacters p.1,
        primitiveCenteredEndpointMaximum x p.1 ψ
  have hbij : (∑ p ∈ S, F p) = ∑ z ∈ T, F (z.1, z.2) := by
    apply Finset.sum_bij (fun p _hp ↦ ⟨p.1, p.2⟩)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpairs, _hdne, hRd⟩
      rcases Finset.mem_filter.mp hpairs with ⟨hprodmem, hprod⟩
      rcases Finset.mem_product.mp hprodmem with ⟨hdmem, hkmem⟩
      have hdpos : 0 < p.1 := (Finset.mem_Ioc.mp hdmem).1
      have hkdiv : p.2 ≤ Q / p.1 := by
        apply (Nat.le_div_iff_mul_le hdpos).2
        simpa [Nat.mul_comm] using hprod
      exact Finset.mem_sigma.mpr ⟨
        Finset.mem_Ioc.mpr ⟨hRd, (Finset.mem_Ioc.mp hdmem).2⟩,
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hkmem).1, hkdiv⟩⟩
    · intro p _hp p' _hp' heq
      apply Prod.ext
      · exact congrArg Sigma.fst heq
      · exact congrArg Sigma.snd heq
    · intro z hz
      rcases z with ⟨d, k⟩
      rcases Finset.mem_sigma.mp hz with ⟨hdmem, hkmem⟩
      have hdBounds := Finset.mem_Ioc.mp hdmem
      have hdpos : 0 < d := (Nat.zero_lt_one.trans_le hR).trans hdBounds.1
      have hkBounds := Finset.mem_Ioc.mp hkmem
      have hprod : d * k ≤ Q := by
        have h := (Nat.le_div_iff_mul_le hdpos).1 hkBounds.2
        simpa [Nat.mul_comm] using h
      have hkQ : k ≤ Q := hkBounds.2.trans (Nat.div_le_self Q d)
      have hpairs : (d, k) ∈ positiveFactorPairs Q := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨
          Finset.mem_Ioc.mpr ⟨hdpos, hdBounds.2⟩,
          Finset.mem_Ioc.mpr ⟨hkBounds.1, hkQ⟩⟩, hprod⟩
      refine ⟨(d, k), Finset.mem_filter.mpr ⟨hpairs, ?_, hdBounds.1⟩, ?_⟩
      · exact (hR.trans_lt hdBounds.1).ne'
      · rfl
    · intro p _hp
      rfl
  have hsum := Finset.sum_sigma' (Finset.Ioc R Q)
    (fun d ↦ Finset.Ioc 0 (Q / d)) (fun d k ↦ F (d, k))
  calc
    (∑ p ∈ S, F p) =
        ∑ d ∈ Finset.Ioc R Q,
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹ *
              ∑ ψ : primitiveCharacters d,
                primitiveCenteredEndpointMaximum x d ψ := by
      simpa [T, F] using hbij.trans hsum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [mul_comm]

theorem largeConductorCenteredMass_le_five_log_meanValueInterval
    (x Q R : ℕ) (hx : 4 ≤ x)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) (hR : 1 ≤ R) :
    largeConductorCenteredMass x Q R ≤
      (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          primitiveRawMeanValueWeight x d / (d : ℝ) := by
  rw [largeConductorCenteredMass_eq_sum_multipliers x Q R hR]
  calc
    (∑ d ∈ Finset.Ioc R Q,
        (∑ ψ : primitiveCharacters d,
          primitiveCenteredEndpointMaximum x d ψ) *
          ∑ k ∈ Finset.Ioc 0 (Q / d),
            ((d * k).totient : ℝ)⁻¹) ≤
        ∑ d ∈ Finset.Ioc R Q,
          (∑ ψ : primitiveCharacters d,
            primitiveCenteredEndpointMaximum x d ψ) *
            ((d.totient : ℝ)⁻¹ *
              ∑ k ∈ Finset.Ioc 0 (Q / d),
                (k.totient : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro d hdmem
      apply mul_le_mul_of_nonneg_left
      · exact sum_inv_totient_mul_le_inv_totient_mul_sum Q d
          ((Nat.zero_lt_one.trans_le hR).trans (Finset.mem_Ioc.mp hdmem).1)
      · exact sum_primitiveCenteredEndpointMaximum_nonneg x d
    _ ≤ ∑ d ∈ Finset.Ioc R Q,
          (∑ ψ : primitiveCharacters d,
            primitiveCenteredEndpointMaximum x d ψ) *
            ((d.totient : ℝ)⁻¹ * (5 * Real.log (x : ℝ))) := by
      apply Finset.sum_le_sum
      intro d hdmem
      have hdBounds := Finset.mem_Ioc.mp hdmem
      have hdpos : 0 < d := (Nat.zero_lt_one.trans_le hR).trans hdBounds.1
      have hK : 0 < Q / d := Nat.div_pos hdBounds.2 hdpos
      have hprefix :
          (∑ k ∈ Finset.Ioc 0 (Q / d), (k.totient : ℝ)⁻¹) ≤
            4 * (1 + Real.log ((Q / d : ℕ) : ℝ)) := by
        simpa [reciprocalTotientPrefix] using
          (reciprocalTotientPrefix_le_four_mul_one_add_log hK)
      have hlog := four_mul_one_add_log_natDiv_lt_five_mul_log
        hx hdpos hdBounds.2 hQsqrt
      apply mul_le_mul_of_nonneg_left
      · apply mul_le_mul_of_nonneg_left (hprefix.trans hlog.le)
        positivity
      · exact sum_primitiveCenteredEndpointMaximum_nonneg x d
    _ = (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveCenteredEndpointMaximum x d ψ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _hd
      ring
    _ = (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          (d.totient : ℝ)⁻¹ *
            ∑ ψ : primitiveCharacters d,
              primitiveRawEndpointMaximum x d ψ := by
      congr 1
      apply Finset.sum_congr rfl
      intro d hdmem
      rw [sum_primitiveCenteredEndpointMaximum_eq_raw x
        (hR.trans_lt (Finset.mem_Ioc.mp hdmem).1)]
    _ = (5 * Real.log (x : ℝ)) *
        ∑ d ∈ Finset.Ioc R Q,
          primitiveRawMeanValueWeight x d / (d : ℝ) := by
      congr 1
      simpa only [Nat.floor_natCast] using
        (sum_interval_invTotient_primitiveRaw_eq_meanValueWeight_div
          x Q (R : ℝ))

end PrimeGap186
