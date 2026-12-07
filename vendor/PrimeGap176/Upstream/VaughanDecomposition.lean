/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.VaughanMeanScales

/-! The finite Vaughan decomposition and the primitive-character endpoint sums for its first three terms. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta BigOperators

theorem arithmeticFunctionLowCutoff_apply_of_lt
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    arithmeticFunctionLowCutoff U f n = 0 := by
  simp [arithmeticFunctionLowCutoff, not_le_of_gt hn]

theorem arithmeticFunctionHighCutoff_apply_of_lt
    {U : ℝ} {f : ArithmeticFunction ℝ} {n : ℕ}
    (hn : U < (n : ℝ)) :
    arithmeticFunctionHighCutoff U f n = f n := by
  change f n - arithmeticFunctionLowCutoff U f n = f n
  rw [arithmeticFunctionLowCutoff_apply_of_lt hn]
  ring

theorem arithmeticFunctionLowCutoff_mul_zeta_apply
    (V : ℝ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    (arithmeticFunctionLowCutoff V f *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      ∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V), f d := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  simp only [arithmeticFunctionLowCutoff, ArithmeticFunction.coe_mk,
    Finset.sum_filter]

theorem moebiusLowCutoff_mul_zeta_apply_of_le
    {V : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ V) :
    (arithmeticFunctionLowCutoff V
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      (1 : ArithmeticFunction ℝ) k := by
  by_cases hk0 : k = 0
  · subst k
    simp [arithmeticFunctionLowCutoff]
  calc
    (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
        ∑ d ∈ k.divisors,
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d :=
      ArithmeticFunction.coe_mul_zeta_apply
    _ = ∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
      apply Finset.sum_congr rfl
      intro d hd
      apply arithmeticFunctionLowCutoff_apply_of_le
      exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
        (Nat.mem_divisors.mp hd).1)).trans hk
    _ = ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k :=
      ArithmeticFunction.coe_mul_zeta_apply.symm
    _ = (1 : ArithmeticFunction ℝ) k := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]

theorem vaughanConvolutionIdentity (U V : ℝ) :
    arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt +
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
            ArithmeticFunction.log -
        arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      (arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt -
        arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) =
      ArithmeticFunction.vonMangoldt := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  unfold arithmeticFunctionHighCutoff
  ring

theorem one_sub_moebiusLowCutoff_mul_zeta_apply
    {V : ℝ} (hV : 1 ≤ V) (k : ℕ) :
    (((1 : ArithmeticFunction ℝ) -
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      if V < (k : ℝ) then
        -∑ d ∈ k.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0) := by
  change (1 : ArithmeticFunction ℝ) k -
      (arithmeticFunctionLowCutoff V
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k = _
  by_cases hk : (k : ℝ) ≤ V
  · rw [moebiusLowCutoff_mul_zeta_apply_of_le hk]
    simp [not_lt_of_ge hk]
  · have hk' : V < (k : ℝ) := lt_of_not_ge hk
    have hk1 : k ≠ 1 := by
      intro hk1
      subst k
      norm_num at hk'
      exact (not_lt_of_ge hV) hk'
    rw [ArithmeticFunction.one_apply_ne hk1,
      arithmeticFunctionLowCutoff_mul_zeta_apply, zero_sub, if_pos hk']

theorem vaughanLambdaThree_apply
    {U V : ℝ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) (n : ℕ) :
    (-(arithmeticFunctionLowCutoff U ArithmeticFunction.vonMangoldt *
        arithmeticFunctionLowCutoff V
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) n =
      -∑ tr ∈ n.divisorsAntidiagonal,
        ∑ md ∈ tr.1.divisorsAntidiagonal.filter
          (fun md : ℕ × ℕ ↦
            (md.1 : ℝ) ≤ U ∧ (md.2 : ℝ) ≤ V),
          ArithmeticFunction.vonMangoldt md.1 *
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) md.2 := by
  rw [ArithmeticFunction.neg_apply, ArithmeticFunction.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro tr htr
  have hmem := Nat.mem_divisorsAntidiagonal.mp htr
  have htr2 : tr.2 ≠ 0 := by
    apply right_ne_zero_of_mul
    rw [hmem.1]
    exact hmem.2
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    if_neg htr2, Nat.cast_one, mul_one, ArithmeticFunction.mul_apply]
  simp only [Finset.sum_filter, arithmeticFunctionLowCutoff,
    ArithmeticFunction.coe_mk]
  apply Finset.sum_congr rfl
  intro md _hmd
  by_cases hm : (md.1 : ℝ) ≤ U
  · by_cases hd : (md.2 : ℝ) ≤ V
    · simp [hm, hd]
    · simp [hm, hd]
  · simp [hm]

theorem vaughanLambdaFour_apply
    {U V : ℝ} (_hU : 1 ≤ U) (hV : 1 ≤ V) (n : ℕ) :
    (arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt -
        arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt *
          arithmeticFunctionLowCutoff V
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      -∑ mk ∈ n.divisorsAntidiagonal.filter
        (fun mk : ℕ × ℕ ↦
          U < (mk.1 : ℝ) ∧ V < (mk.2 : ℝ)),
        ArithmeticFunction.vonMangoldt mk.1 *
          ∑ d ∈ mk.2.divisors.filter
            (fun d : ℕ ↦ (d : ℝ) ≤ V),
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d := by
  let H := arithmeticFunctionHighCutoff U ArithmeticFunction.vonMangoldt
  let M := arithmeticFunctionLowCutoff V
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hrearrange : H - H * M * Z = H * (1 - M * Z) := by ring
  change (H - H * M * Z) n = _
  rw [hrearrange, ArithmeticFunction.mul_apply,
    ← Finset.sum_neg_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro mk _hmk
  change H mk.1 * ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 = _
  rw [show ((1 : ArithmeticFunction ℝ) - M * Z) mk.2 =
      if V < (mk.2 : ℝ) then
        -∑ d ∈ mk.2.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ V),
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d
      else 0 by exact one_sub_moebiusLowCutoff_mul_zeta_apply hV mk.2]
  by_cases hm : U < (mk.1 : ℝ)
  · change arithmeticFunctionHighCutoff U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [arithmeticFunctionHighCutoff_apply_of_lt hm]
    by_cases hk : V < (mk.2 : ℝ)
    · simp [hm, hk]
    · simp [hm, hk]
  · have hmle : (mk.1 : ℝ) ≤ U := le_of_not_gt hm
    change arithmeticFunctionHighCutoff U
        ArithmeticFunction.vonMangoldt mk.1 * _ = _
    rw [arithmeticFunctionHighCutoff_apply_of_le hmle]
    simp [hm]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
open scoped ArithmeticFunction.vonMangoldt

theorem twistedChebyshevSum_eq_vaughanTwistedSums
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (χ : DirichletCharacter ℂ q) :
    twistedChebyshevSum y q χ =
      vaughanTwistedSumOne U y q χ +
      vaughanTwistedSumTwo V y q χ +
      vaughanTwistedSumThree U V y q χ +
      vaughanTwistedSumFour U V y q χ := by
  unfold twistedChebyshevSum vaughanTwistedSumOne
    vaughanTwistedSumTwo vaughanTwistedSumThree vaughanTwistedSumFour
  rw [Finset.sum_filter]
  simp_rw [← vaughanLambdaTwo_apply,
    ← vaughanLambdaThree_apply hU hV,
    ← vaughanLambdaFour_apply hU hV]
  have hS1 :
      (∑ n ∈ Finset.Icc 1 y,
        if (n : ℝ) ≤ U then
          χ n * (ArithmeticFunction.vonMangoldt n : ℂ)
        else 0) =
      ∑ n ∈ Finset.Icc 1 y,
        χ n *
          (arithmeticFunctionLowCutoff U
            ArithmeticFunction.vonMangoldt n : ℂ) := by
    apply Finset.sum_congr rfl
    intro n _hn
    by_cases hnU : (n : ℝ) ≤ U
    · rw [if_pos hnU, arithmeticFunctionLowCutoff_apply_of_le hnU]
    · rw [if_neg hnU,
        arithmeticFunctionLowCutoff_apply_of_lt (lt_of_not_ge hnU)]
      simp
  rw [hS1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [← mul_add, ← mul_add, ← mul_add]
  congr 1
  rw [← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add]
  simpa only [sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply] using
    (congrArg (fun f : ArithmeticFunction ℝ ↦ (f n : ℂ))
      (vaughanConvolutionIdentity U V)).symm

theorem twistedChebyshevSum_eq_vaughanFiveTerms
    {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (y q : ℕ) (chi : DirichletCharacter ℂ q) :
    twistedChebyshevSum y q chi =
      vaughanTwistedSumOne U y q chi +
      vaughanTwistedSumTwo V y q chi -
      vaughanTwistedSumThreeSmall U V y q chi -
      vaughanTwistedSumThreeLarge U V y q chi +
      vaughanTwistedSumFour U V y q chi := by
  rw [twistedChebyshevSum_eq_vaughanTwistedSums hU hV]
  have hthree :
      vaughanTwistedSumThree U V y q chi =
        -(vaughanTwistedSumThreeSmall U V y q chi +
          vaughanTwistedSumThreeLarge U V y q chi) := by
    rw [← neg_vaughanTwistedSumThree_eq_small_add_large hU hV]
    simp
  rw [hthree]
  ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff

theorem norm_vaughanTwistedSumTwo_lt_sqrt_mul_cutoff_mul_log_sq
    {Q V : ℝ} {x y q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hyx : y ≤ x)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    ‖vaughanTwistedSumTwo V y q chi‖ <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  let : NeZero q := ⟨Nat.ne_zero_of_lt hq⟩
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.zero_lt_of_lt hq
  have hsqrtq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqpos
  have hlogq : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast hq)
  have hC : 0 ≤ Real.sqrt (q : ℝ) * Real.log (q : ℝ) :=
    (mul_pos hsqrtq hlogq).le
  have hxReal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hsqrtxlt : Real.sqrt (x : ℝ) < (x : ℝ) :=
    Real.sqrt_lt_self_iff.mpr hxReal
  have hxle : (x : ℝ) ≤ (x : ℝ) * V := by
    nlinarith [show (0 : ℝ) < x by positivity]
  have hq_lt_xV : (q : ℝ) < (x : ℝ) * V :=
    (hqQ.trans hQsqrt).trans_lt (hsqrtxlt.trans_le hxle)
  have hxVpos : 0 < (x : ℝ) * V := by positivity
  have hlogq_lt : Real.log (q : ℝ) < Real.log ((x : ℝ) * V) :=
    Real.strictMonoOn_log hqpos hxVpos hq_lt_xV
  have hlogxVpos : 0 < Real.log ((x : ℝ) * V) :=
    Real.log_pos (hxReal.trans_le hxle)
  by_cases hyzero : y = 0
  · subst y
    rw [vaughanTwistedSumTwo_eq_divisorLogSums]
    simpa [vaughanSecondTermIndices] using
      mul_pos (mul_pos hsqrtq (zero_lt_one.trans_le hV)) (sq_pos_of_pos hlogxVpos)
  have hy : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hyzero
  have hbase := norm_vaughanTwistedSumTwo_le_cutoff_mul_of_intervalBound
    hV hy hC chi (fun _d _hd a _ha ↦
      (norm_dirichletCharacterIntervalSum_lt_sqrt_mul_log
        hq chi hchi a (y / _d)).le)
  have hy_le_xV : (y : ℝ) ≤ (x : ℝ) * V := by
    exact (by exact_mod_cast hyx : (y : ℝ) ≤ x) |>.trans hxle
  have hlogy_le : Real.log (y : ℝ) ≤ Real.log ((x : ℝ) * V) :=
    Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) hy_le_xV
  have hlogs :
      Real.log (y : ℝ) * Real.log (q : ℝ) <
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    calc
      Real.log (y : ℝ) * Real.log (q : ℝ) ≤
          Real.log ((x : ℝ) * V) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hlogy_le hlogq.le
      _ < Real.log ((x : ℝ) * V) * Real.log ((x : ℝ) * V) :=
        mul_lt_mul_of_pos_left hlogq_lt hlogxVpos
      _ = (Real.log ((x : ℝ) * V)) ^ 2 := by ring
  calc
    ‖vaughanTwistedSumTwo V y q chi‖ ≤
        V * Real.log (y : ℝ) *
          (Real.sqrt (q : ℝ) * Real.log (q : ℝ)) := hbase
    _ = Real.sqrt (q : ℝ) * V *
        (Real.log (y : ℝ) * Real.log (q : ℝ)) := by ring
    _ < Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      gcongr

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ContDiff
attribute [local instance] PrimeGap186.primitiveCharactersOneUnique

noncomputable def vaughanTwistedSumTwoEndpointMaximum
    (V : ℝ) (x q : ℕ) (chi : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumTwo V y q chi‖)
  else 0

theorem vaughanTwistedSumTwoEndpointMaximum_level_one_lt_endpoint_mul_log_sq
    {V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hV : 1 ≤ V)
    (chi : DirichletCharacter ℂ 1) :
    vaughanTwistedSumTwoEndpointMaximum V x 1 chi <
      (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold vaughanTwistedSumTwoEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y hy
  exact norm_vaughanTwistedSumTwo_level_one_lt_endpoint_mul_log_sq
    hx hV (Finset.mem_Icc.mp hy).2 chi

theorem vaughanTwistedSumTwoEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
    {Q V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive) :
    vaughanTwistedSumTwoEndpointMaximum V x q chi <
      Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  unfold vaughanTwistedSumTwoEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y hy
  exact norm_vaughanTwistedSumTwo_lt_sqrt_mul_cutoff_mul_log_sq
    hx hV (Finset.mem_Icc.mp hy).2 hq hqQ hQsqrt chi hchi

theorem weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_le
    {V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  have hmass :
      (∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
    calc
      (∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
          ∑ _chi : primitiveCharacters q,
            Real.sqrt (q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2 := by
        apply Finset.sum_le_sum
        intro chi _hchi
        exact (vaughanTwistedSumTwoEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
          hx hV hq (by exact_mod_cast hqQ) hQsqrt chi.1 chi.2).le
      _ = (Fintype.card (primitiveCharacters q) : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2) := by
        gcongr
        exact_mod_cast card_primitiveCharacters_le_totient hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      field_simp

theorem sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_rest_le
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hVsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_le
        hx hV (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
              (Real.log ((x : ℝ) * V)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * V *
                (Real.log ((x : ℝ) * V)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
            (Real.log ((x : ℝ) * V)) ^ 2 := by ring

theorem sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_lt
    {V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hV : 1 ≤ V) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ chi : primitiveCharacters q,
          vaughanTwistedSumTwoEndpointMaximum V x q chi.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ chi : primitiveCharacters 1,
            vaughanTwistedSumTwoEndpointMaximum V x 1 chi.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact vaughanTwistedSumTwoEndpointMaximum_level_one_lt_endpoint_mul_log_sq
      hx hV primitiveCharacterOne.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ chi : primitiveCharacters q,
            vaughanTwistedSumTwoEndpointMaximum V x q chi.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ chi : primitiveCharacters 1,
              vaughanTwistedSumTwoEndpointMaximum V x 1 chi.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ chi : primitiveCharacters q,
                vaughanTwistedSumTwoEndpointMaximum V x q chi.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ chi : primitiveCharacters q,
              vaughanTwistedSumTwoEndpointMaximum V x q chi.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * V)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V *
          (Real.log ((x : ℝ) * V)) ^ 2 :=
      add_lt_add_of_lt_of_le honeValue
        (sum_weightedPrimitiveVaughanTwistedSumTwoEndpointMaximum_rest_le
          hx hV hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * V) *
        (Real.log ((x : ℝ) * V)) ^ 2 := by ring

noncomputable def vaughanTwistedSumThreeSmallEndpointMaximum
    (U V : ℝ) (x q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 x).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
      (fun y ↦ ‖vaughanTwistedSumThreeSmall U V y q χ‖)
  else 0

theorem vaughanTwistedSumThreeSmallEndpointMaximum_level_one_lt_endpoint_mul_log_sq
    {U V : ℝ} {x : ℕ} (hx : 4 ≤ x) (hU : 1 ≤ U)
    (χ : DirichletCharacter ℂ 1) :
    vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ <
      (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold vaughanTwistedSumThreeSmallEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y hy
  exact norm_vaughanTwistedSumThreeSmall_level_one_lt_endpoint_mul_log_sq
    hx hU (Finset.mem_Icc.mp hy).2 χ

theorem vaughanTwistedSumThreeSmallEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
    {Q U V : ℝ} {x q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : (q : ℝ) ≤ Q)
    (hQsqrt : Q ≤ Real.sqrt (x : ℝ))
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ <
      Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  unfold vaughanTwistedSumThreeSmallEndpointMaximum
  rw [dif_pos (by omega)]
  apply (Finset.sup'_lt_iff _).mpr
  intro y _hy
  exact norm_vaughanTwistedSumThreeSmall_lt_sqrt_mul_cutoff_mul_log_sq
    hx hU hq hqQ hQsqrt χ hχ

theorem weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_le
    {U V : ℝ} {x Q q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hq : 1 < q) (hqQ : q ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 ≤
      (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hphi : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hboundNonneg :
      0 ≤ Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  have hmass :
      (∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
        (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
    calc
      (∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
          ∑ _χ : primitiveCharacters q,
            Real.sqrt (q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2 := by
        apply Finset.sum_le_sum
        intro χ _hχ
        exact
          (vaughanTwistedSumThreeSmallEndpointMaximum_lt_sqrt_mul_cutoff_mul_log_sq
            hx hU hq (by exact_mod_cast hqQ) hQsqrt χ.1 χ.2).le
      _ = (Fintype.card (primitiveCharacters q) : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        simp
      _ ≤ (q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2) := by
        gcongr
        exact_mod_cast card_primitiveCharacters_le_totient hqpos
  calc
    (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 ≤
      (q : ℝ) / (q.totient : ℝ) *
        ((q.totient : ℝ) *
          (Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2)) := by
      gcongr
    _ = (q : ℝ) * Real.sqrt (q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      field_simp

theorem sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_rest_le
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 1 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
      (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hUsqrtNonneg :
      0 ≤ Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
    positivity
  calc
    (∑ q ∈ Finset.Ioc 1 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) ≤
        ∑ q ∈ Finset.Ioc 1 Q,
          (q : ℝ) * Real.sqrt (q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_le
        hx hU (Finset.mem_Ioc.mp hq).1 (Finset.mem_Ioc.mp hq).2 hQsqrt
    _ ≤ ∑ _q ∈ Finset.Ioc 1 Q,
        (Q : ℝ) * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hqQ : (q : ℝ) ≤ Q := by
        exact_mod_cast (Finset.mem_Ioc.mp hq).2
      have hsqrt : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hqQ
      gcongr
    _ ≤ (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (Finset.Ioc 1 Q).card *
            ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
              (Real.log ((x : ℝ) * U)) ^ 2) ≤
            (Q : ℝ) *
              ((Q : ℝ) * Real.sqrt (Q : ℝ) * U *
                (Real.log ((x : ℝ) * U)) ^ 2) := by
          gcongr
          exact_mod_cast (show (Finset.Ioc 1 Q).card ≤ Q by
            simp [Nat.card_Ioc])
        _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
            (Real.log ((x : ℝ) * U)) ^ 2 := by ring

theorem sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_lt
    {U V : ℝ} {x Q : ℕ}
    (hx : 4 ≤ x) (hU : 1 ≤ U) (hQ : 2 ≤ Q)
    (hQsqrt : (Q : ℝ) ≤ Real.sqrt (x : ℝ)) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ χ : primitiveCharacters q,
          vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) <
      ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by
  have hone : 1 ∈ Finset.Ioc 0 Q :=
    Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have honeValue :
      (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
          ∑ χ : primitiveCharacters 1,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ.1 <
        (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 := by
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul]
    rw [Fintype.sum_unique]
    exact
      vaughanTwistedSumThreeSmallEndpointMaximum_level_one_lt_endpoint_mul_log_sq
        hx hU primitiveCharacterOne.1
  have hsplit : Finset.Ioc 0 Q \ {1} = Finset.Ioc 1 Q := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_singleton]
    omega
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ χ : primitiveCharacters q,
            vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) =
        (1 : ℝ) / ((1 : ℕ).totient : ℝ) *
            ∑ χ : primitiveCharacters 1,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x 1 χ.1 +
          ∑ q ∈ Finset.Ioc 1 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ χ : primitiveCharacters q,
                vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1 := by
      rw [← hsplit, Finset.sdiff_singleton_eq_erase]
      simpa only [Nat.cast_one] using
        (Finset.add_sum_erase (M := ℝ) (Finset.Ioc 0 Q)
        (fun q : ℕ ↦
          (q : ℝ) / (q.totient : ℝ) *
            ∑ χ : primitiveCharacters q,
              vaughanTwistedSumThreeSmallEndpointMaximum U V x q χ.1) hone).symm
    _ < (x : ℝ) * (Real.log ((x : ℝ) * U)) ^ 2 +
        (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U *
          (Real.log ((x : ℝ) * U)) ^ 2 :=
      add_lt_add_of_lt_of_le honeValue
        (sum_weightedPrimitiveVaughanTwistedSumThreeSmallEndpointMaximum_rest_le
          hx hU hQsqrt)
    _ = ((x : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * U) *
        (Real.log ((x : ℝ) * U)) ^ 2 := by ring

end PrimeGap186
