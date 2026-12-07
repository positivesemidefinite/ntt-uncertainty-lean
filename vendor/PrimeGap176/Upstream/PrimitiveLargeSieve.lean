/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.OrdinaryConductorSplit
import PrimeGap176.Upstream.PrimitiveCharacterIntervals

/-! The multiplicative large sieve for primitive characters, including the bilinear interval version. -/

noncomputable section

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

noncomputable def dirichletCharacterUnitTransform
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : (ZMod q)ˣ, χ⁻¹ (a : ZMod q) * b a

theorem sum_norm_sq_dirichletCharacterUnitTransform
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖dirichletCharacterUnitTransform b χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  have hcomplex :
      (∑ χ : DirichletCharacter ℂ q,
        star (dirichletCharacterUnitTransform b χ) *
          dirichletCharacterUnitTransform b χ) =
        (q.totient : ℂ) * ∑ a : (ZMod q)ˣ, star (b a) * b a := by
    simp_rw [dirichletCharacterUnitTransform, star_sum, star_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ χ : DirichletCharacter ℂ q,
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                (χ⁻¹ (c : ZMod q) * b c)) =
          ∑ a : (ZMod q)ˣ,
            ∑ c : (ZMod q)ˣ,
              ∑ χ : DirichletCharacter ℂ q,
                (star (b a) * star (χ⁻¹ (a : ZMod q))) *
                  (χ⁻¹ (c : ZMod q) * b c) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _ha
        rw [Finset.sum_comm]
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              ∑ χ : DirichletCharacter ℂ q,
                star (χ⁻¹ (a : ZMod q)) * χ⁻¹ (c : ZMod q) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro c _hc
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _hχ
        ring
      _ = ∑ a : (ZMod q)ˣ,
          ∑ c : (ZMod q)ˣ,
            (star (b a) * b c) *
              (if a = c then (q.totient : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro c _hc
        congr 1
        simp_rw [MulChar.star_apply', inv_inv]
        simp_rw [MulChar.inv_apply_eq_inv']
        simpa only [ZMod.inv_coe_unit, map_units_inv, mul_comm, Units.val_inj, eq_comm] using
          (DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (a : ZMod q))
      _ = ∑ a : (ZMod q)ˣ,
          (q.totient : ℂ) * (star (b a) * b a) := by
        apply Finset.sum_congr rfl
        intro a _ha
        simp
        ring
  rw [Complex.star_def] at hcomplex
  simp_rw [← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at hcomplex
  exact_mod_cast hcomplex

theorem sum_norm_sq_primitiveCharacterUnitTransform_le
    {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ ψ : primitiveCharacters q,
      ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2) ≤
      (q.totient : ℝ) * ∑ a : (ZMod q)ˣ, ‖b a‖ ^ 2 := by
  classical
  rw [← sum_norm_sq_dirichletCharacterUnitTransform]
  calc
    _ = ∑ χ ∈ (Finset.univ : Finset (primitiveCharacters q)).image Subtype.val,
        ‖dirichletCharacterUnitTransform b χ‖ ^ 2 :=
      (Finset.sum_image Subtype.val_injective.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun χ _ _ => sq_nonneg _)

theorem sum_units_invCharacter_mul_stdAddChar_eq_sum_zmod
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    (∑ u : (ZMod q)ˣ,
      χ⁻¹ (u : ZMod q) * ZMod.stdAddChar ((u : ZMod q) * n)) =
      ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (a * n) := by
  refine Fintype.sum_of_injective ((↑) : (ZMod q)ˣ → ZMod q)
    Units.val_injective _ _ ?_ (fun _ ↦ rfl)
  intro a ha
  simp [MulChar.map_nonunit χ⁻¹ (show ¬ IsUnit a from ha)]

theorem dirichletCharacterUnitTransform_additive_eq_gaussSum_mul_twist
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ)
    (ψ : primitiveCharacters q) :
    dirichletCharacterUnitTransform
        (fun u ↦ ∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) ψ.1 =
      gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
  unfold dirichletCharacterUnitTransform
  calc
    (∑ u : (ZMod q)ˣ,
        ψ.1⁻¹ (u : ZMod q) *
          ∑ n ∈ s,
            c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) =
        ∑ u : (ZMod q)ˣ,
          ∑ n ∈ s,
            ψ.1⁻¹ (u : ZMod q) *
              (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      apply Finset.sum_congr rfl
      intro u _hu
      rw [Finset.mul_sum]
    _ = ∑ n ∈ s,
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            (c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ s, c n *
        ∑ u : (ZMod q)ˣ,
          ψ.1⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _hu
      ring
    _ = ∑ n ∈ s, c n *
        (ψ.1 (n : ZMod q) * gaussSum ψ.1⁻¹ ZMod.stdAddChar) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [sum_units_invCharacter_mul_stdAddChar_eq_sum_zmod]
      rw [primitive_fourier_expansion (χ := ψ.1) ψ.2 (n : ZMod q)]
    _ = gaussSum ψ.1⁻¹ ZMod.stdAddChar *
        ∑ n ∈ s, c n * ψ.1 n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      ring

theorem weighted_sum_norm_sq_primitiveTwists_le_unitAdditiveSums
    {q : ℕ} [NeZero q] (s : Finset ℕ) (c : ℕ → ℂ) :
    (q : ℝ) / (q.totient : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ,
        ‖∑ n ∈ s,
          c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))‖ ^ 2 := by
  let b : (ZMod q)ˣ → ℂ := fun u ↦
    ∑ n ∈ s, c n * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))
  have hphi : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  have htransform (ψ : primitiveCharacters q) :
      ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 =
        (q : ℝ) * ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    have hψinv : ψ.1⁻¹.IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
      exact ψ.2
    rw [dirichletCharacterUnitTransform_additive_eq_gaussSum_mul_twist]
    rw [norm_mul, mul_pow,
      norm_gaussSum_stdAddChar_of_isPrimitive ψ.1⁻¹ hψinv]
    rw [Real.sq_sqrt (Nat.cast_nonneg q)]
  have hsum :
      (∑ ψ : primitiveCharacters q,
        ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2) =
        (q : ℝ) *
          ∑ ψ : primitiveCharacters q,
            ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 := by
    simp_rw [htransform, Finset.mul_sum]
  have hparseval := sum_norm_sq_primitiveCharacterUnitTransform_le b
  rw [div_mul_eq_mul_div, div_le_iff₀ hphi]
  calc
    (q : ℝ) *
        ∑ ψ : primitiveCharacters q,
          ‖∑ n ∈ s, c n * ψ.1 n‖ ^ 2 =
        ∑ ψ : primitiveCharacters q,
          ‖dirichletCharacterUnitTransform b ψ.1‖ ^ 2 := hsum.symm
    _ ≤ (q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2 := hparseval
    _ = (∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2) * (q.totient : ℝ) := by ring

abbrev positiveModuliUpTo (Q : ℕ) :=
  {q : ℕ // q ∈ Finset.Icc 1 Q}

abbrev reducedFractionIndices (Q : ℕ) :=
  Σ q : positiveModuliUpTo Q, (ZMod q.1)ˣ

noncomputable instance reducedFractionIndicesFintype (Q : ℕ) :
    Fintype (reducedFractionIndices Q) := Fintype.ofFinite _

@[instance] theorem positiveModulusNeZero {Q : ℕ}
    (q : positiveModuliUpTo Q) : NeZero q.1 :=
  ⟨by
    have hq := q.2
    simp only [Finset.mem_Icc] at hq
    omega⟩

noncomputable def reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) : UnitAddCircle :=
  ZMod.toAddCircle (x.2 : ZMod x.1.1)

noncomputable def unitAddCircleAddChar : AddChar UnitAddCircle ℂ :=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar

theorem unitAddCircleAddChar_nsmul_reducedFractionPoint
    {Q : ℕ} (x : reducedFractionIndices Q) (n : ℕ) :
    unitAddCircleAddChar (n • reducedFractionPoint x) =
      ZMod.stdAddChar ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
  calc
    unitAddCircleAddChar (n • reducedFractionPoint x) =
        unitAddCircleAddChar (reducedFractionPoint x) ^ n :=
      AddChar.map_nsmul_eq_pow _ _ _
    _ = ZMod.stdAddChar (x.2 : ZMod x.1.1) ^ n := by
      rfl
    _ = ZMod.stdAddChar (n • (x.2 : ZMod x.1.1)) := by
      rw [AddChar.map_nsmul_eq_pow]
    _ = ZMod.stdAddChar
        ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
      congr 1
      simp [nsmul_eq_mul, mul_comm]

theorem addOrderOf_coe_unit {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) :
    addOrderOf (u : ZMod q) = q := by
  rw [← ZMod.natCast_zmod_val (u : ZMod q)]
  rw [ZMod.addOrderOf_coe (u : ZMod q).val (NeZero.ne q)]
  have hu := ZMod.val_coe_unit_coprime u
  rw [Nat.gcd_comm, hu.gcd_eq_one, Nat.div_one]

theorem addOrderOf_reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) :
    addOrderOf (reducedFractionPoint x) = x.1.1 := by
  rw [reducedFractionPoint,
    addOrderOf_injective _ (ZMod.toAddCircle_injective _),
    addOrderOf_coe_unit]

theorem reducedFractionPoint_injective {Q : ℕ} :
    Function.Injective
      (reducedFractionPoint : reducedFractionIndices Q → UnitAddCircle) := by
  intro x y hxy
  have hq : x.1.1 = y.1.1 := by
    rw [← addOrderOf_reducedFractionPoint x,
      ← addOrderOf_reducedFractionPoint y, hxy]
  rcases x with ⟨q, u⟩
  rcases y with ⟨r, v⟩
  have hqr : q = r := Subtype.ext hq
  subst r
  have huv : u = v := by
    apply Units.ext
    apply ZMod.toAddCircle_injective q.1
    exact hxy
  subst v
  exact Sigma.ext_iff.mpr ⟨rfl, HEq.rfl⟩

theorem one_div_sq_le_dist_reducedFractionPoint
    {Q : ℕ} {x y : reducedFractionIndices Q} (hxy : x ≠ y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤
      dist (reducedFractionPoint x) (reducedFractionPoint y) := by
  have hxq := x.1.2
  have hyq := y.1.2
  simp only [Finset.mem_Icc] at hxq hyq
  have hQ : 0 < Q := by omega
  have hxzero : x.1.1 • reducedFractionPoint x = 0 := by
    rw [← addOrderOf_reducedFractionPoint x, addOrderOf_nsmul_eq_zero]
  have hyzero : y.1.1 • reducedFractionPoint y = 0 := by
    rw [← addOrderOf_reducedFractionPoint y, addOrderOf_nsmul_eq_zero]
  have hproduct :
      (x.1.1 * y.1.1) •
          (reducedFractionPoint x - reducedFractionPoint y) = 0 := by
    rw [nsmul_sub]
    rw [mul_nsmul, hxzero, nsmul_zero]
    rw [mul_comm, mul_nsmul, hyzero, nsmul_zero, sub_zero]
  have hproduct_pos : 0 < x.1.1 * y.1.1 := Nat.mul_pos hxq.1 hyq.1
  have hfinite :
      IsOfFinAddOrder (reducedFractionPoint x - reducedFractionPoint y) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨x.1.1 * y.1.1, hproduct_pos, hproduct⟩
  have hdiff : reducedFractionPoint x - reducedFractionPoint y ≠ 0 :=
    sub_ne_zero.mpr (reducedFractionPoint_injective.ne hxy)
  have horder :
      addOrderOf (reducedFractionPoint x - reducedFractionPoint y) ≤
        x.1.1 * y.1.1 :=
    addOrderOf_le_of_nsmul_eq_zero hproduct_pos hproduct
  have hunit :
      (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  rw [dist_eq_norm]
  rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hQ))]
  calc
    (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := hunit
    _ ≤ ((x.1.1 * y.1.1 : ℕ) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      gcongr
    _ ≤ (Q : ℝ) ^ 2 *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_cast
      nlinarith
    _ = ‖reducedFractionPoint x - reducedFractionPoint y‖ *
          (Q : ℝ) ^ 2 := by ring

theorem sum_weighted_norm_mul_primitiveTwists_le
    (Q : ℕ)
    (A B : (q : ℕ) → primitiveCharacters q → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q, ‖A q psi * B q psi‖) ≤
      Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖A q psi‖ ^ 2) *
        Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖B q psi‖ ^ 2) := by
  classical
  let indices : Finset (Σ q : ℕ, primitiveCharacters q) :=
    (Finset.Ioc 0 Q).sigma fun q => (Finset.univ : Finset (primitiveCharacters q))
  have hw (q : ℕ) : 0 ≤ (q : ℝ) / (q.totient : ℝ) := by positivity
  have hprod (q : ℕ) (a b : ℝ) :
      (Real.sqrt ((q : ℝ) / (q.totient : ℝ)) * a) *
        (Real.sqrt ((q : ℝ) / (q.totient : ℝ)) * b) =
      ((q : ℝ) / (q.totient : ℝ)) * (a * b) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw q)]
  simpa only [indices, Finset.sum_sigma, Finset.mul_sum, norm_mul, mul_pow,
    hprod, Real.sq_sqrt, hw] using
    Real.sum_mul_le_sqrt_mul_sqrt indices
      (fun z => Real.sqrt ((z.1 : ℝ) / (z.1.totient : ℝ)) * ‖A z.1 z.2‖)
      (fun z => Real.sqrt ((z.1 : ℝ) / (z.1.totient : ℝ)) * ‖B z.1 z.2‖)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Set

noncomputable def centeredRepresentative (z : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z

theorem norm_eq_abs_centeredRepresentative (z : UnitAddCircle) :
    ‖z‖ = |PrimeGap186.centeredRepresentative z| := by
  have hmem : PrimeGap186.centeredRepresentative z ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
    have hz := (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z).property
    constructor
    · exact hz.1
    · dsimp [PrimeGap186.centeredRepresentative]
      linarith [hz.2]
  have habs : |PrimeGap186.centeredRepresentative z| ≤ (1 / 2 : ℝ) :=
    abs_le.mpr ⟨hmem.1, hmem.2.le⟩
  simpa only [PrimeGap186.centeredRepresentative, AddCircle.coe_equivIco] using
    (AddCircle.norm_coe_eq_abs_iff 1
      (x := PrimeGap186.centeredRepresentative z) one_ne_zero).2
      (by simpa using habs)

theorem dist_le_abs_centeredRepresentative_sub_sub
    (a b base : UnitAddCircle) :
    dist a b ≤
      |PrimeGap186.centeredRepresentative (a - base) -
        PrimeGap186.centeredRepresentative (b - base)| := by
  rw [dist_eq_norm]
  have hcoe :
      ((PrimeGap186.centeredRepresentative (a - base) -
        PrimeGap186.centeredRepresentative (b - base) : ℝ) : UnitAddCircle) = a - b := by
    change (PrimeGap186.centeredRepresentative (a - base) : UnitAddCircle) -
      (PrimeGap186.centeredRepresentative (b - base) : UnitAddCircle) = a - b
    simp only [PrimeGap186.centeredRepresentative, AddCircle.coe_equivIco]
    abel
  calc
    ‖a - b‖ =
        ‖((PrimeGap186.centeredRepresentative (a - base) -
          PrimeGap186.centeredRepresentative (b - base) : ℝ) : UnitAddCircle)‖ := by rw [hcoe]
    _ ≤ |PrimeGap186.centeredRepresentative (a - base) -
        PrimeGap186.centeredRepresentative (b - base)| :=
      QuotientAddGroup.norm_mk_le_norm

noncomputable def packingBin {ι : Type*}
    (y : ι → UnitAddCircle) (i j : ι) (δ : ℝ) : ℕ :=
  ⌊|PrimeGap186.centeredRepresentative (y j - y i)| / δ⌋₊

noncomputable def packingKey {ι : Type*} (y : ι → UnitAddCircle) (i : ι) (δ : ℝ)
    (j : {j // j ≠ i}) : ℕ ⊕ ℕ :=
  if 0 ≤ PrimeGap186.centeredRepresentative (y j - y i) then
    Sum.inl (PrimeGap186.packingBin y i j δ)
  else
    Sum.inr (PrimeGap186.packingBin y i j δ)

theorem packingKey_injective {ι : Type*}
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) :
    Function.Injective (PrimeGap186.packingKey y i δ) := by
  intro a b hab
  by_contra hab'
  have hab_val : (a : ι) ≠ b := fun h => hab' (Subtype.ext h)
  have hsep_ab : δ ≤ dist (y a) (y b) := hsep hab_val
  let ca := PrimeGap186.centeredRepresentative (y a - y i)
  let cb := PrimeGap186.centeredRepresentative (y b - y i)
  have hmetric : dist (y a) (y b) ≤ |ca - cb| := by
    simpa [ca, cb] using PrimeGap186.dist_le_abs_centeredRepresentative_sub_sub (y a) (y b) (y i)
  have hfloor_bounds (c : ℝ) :
      ((⌊|c| / δ⌋₊ : ℕ) : ℝ) * δ ≤ |c| ∧
        |c| < (((⌊|c| / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
    constructor
    · exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le))
    · exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|c| / δ))
  have hba := hfloor_bounds ca
  have hbb := hfloor_bounds cb
  by_cases ha : 0 ≤ ca <;> by_cases hb : 0 ≤ cb
  · have hn : PrimeGap186.packingBin y i a δ = PrimeGap186.packingBin y i b δ := by
      simpa [PrimeGap186.packingKey, ca, cb, ha, hb] using hab
    have hca : |ca| = ca := abs_of_nonneg ha
    have hcb : |cb| = cb := abs_of_nonneg hb
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [PrimeGap186.packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith
  · exfalso
    simp [PrimeGap186.packingKey, ca, cb, ha, hb] at hab
  · exfalso
    simp [PrimeGap186.packingKey, ca, cb, ha, hb] at hab
  · have hn : PrimeGap186.packingBin y i a δ = PrimeGap186.packingBin y i b δ := by
      simpa [PrimeGap186.packingKey, ca, cb, ha, hb] using hab
    have hca : |ca| = -ca := abs_of_nonpos (le_of_not_ge ha)
    have hcb : |cb| = -cb := abs_of_nonpos (le_of_not_ge hb)
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [PrimeGap186.packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith

noncomputable def packingMajorant (δ : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
    (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)

theorem hasSum_packingMajorant (δ : ℝ) :
    HasSum (PrimeGap186.packingMajorant δ) (Real.pi ^ 2 / (3 * δ ^ 2)) := by
  have hnat :
      HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2) :=
    hasSum_zeta_two.div_const (δ ^ 2)
  convert HasSum.sum (f := PrimeGap186.packingMajorant δ) hnat hnat using 1
  ring

theorem packingTerm_le_majorant {ι : Type*}
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) (j : {j // j ≠ i}) :
    (dist (y i) (y j) ^ 2)⁻¹ ≤ PrimeGap186.packingMajorant δ (PrimeGap186.packingKey y i δ j) := by
  let c := PrimeGap186.centeredRepresentative (y j - y i)
  let n := PrimeGap186.packingBin y i j δ
  have hsep_ij : δ ≤ dist (y i) (y j) := hsep (Ne.symm j.property)
  have hdist : dist (y i) (y j) = |c| := by
    rw [dist_comm, dist_eq_norm, PrimeGap186.norm_eq_abs_centeredRepresentative]
  have hn_le : (n : ℝ) * δ ≤ dist (y i) (y j) := by
    rw [hdist]
    exact (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le) :
        (n : ℝ) ≤ |c| / δ)
  have hratio : 1 ≤ |c| / δ := by
    apply (le_div_iff₀ hδ).2
    simpa [← hdist] using hsep_ij
  have hn_pos : 0 < n :=
    Nat.floor_pos.mpr hratio
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hn_pos) hδ
  have hsquare : ((n : ℝ) * δ) ^ 2 ≤ dist (y i) (y j) ^ 2 :=
    (sq_le_sq₀ hnδ_pos.le (dist_nonneg : 0 ≤ dist (y i) (y j))).2 hn_le
  have hinv : (dist (y i) (y j) ^ 2)⁻¹ ≤ (((n : ℝ) * δ) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hnδ_pos) hsquare
  by_cases hc : 0 ≤ c <;>
    simpa [PrimeGap186.packingMajorant, PrimeGap186.packingKey, PrimeGap186.packingBin, c, n, hc,
      mul_pow, mul_inv_rev, div_eq_mul_inv, mul_comm] using hinv

theorem sum_inv_sq_circle_dist_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) <
      Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  have hpair : Pairwise fun j k => δ ≤ dist (y j) (y k) := fun j k hjk => hsep j k hjk
  let J := {j // j ≠ i}
  let f : J → ℝ := fun j => (dist (y i) (y j) ^ 2)⁻¹
  let e : J → ℕ ⊕ ℕ := packingKey y i δ
  let g : ℕ ⊕ ℕ → ℝ := packingMajorant δ
  let S : Finset (ℕ ⊕ ℕ) := Finset.univ.image e
  let project : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  let T : Finset ℕ := insert 0 (S.image project)
  obtain ⟨m, hm⟩ := Finset.exists_notMem T
  have hm_zero : m ≠ 0 := by
    intro hm0
    apply hm
    simp [T, hm0]
  let missing : ℕ ⊕ ℕ := Sum.inl m
  have hmissing : missing ∉ S := by
    intro hmem
    apply hm
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨missing, hmem, by simp [project, missing]⟩
  have hmissing_pos : 0 < g missing := by
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_zero
    simp only [g, missing, packingMajorant, Sum.elim_inl]
    positivity
  have hsum_le : (∑ j : J, f j) ≤ ∑ j : J, g (e j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact packingTerm_le_majorant y i hδ hpair j
  have hreindex : (∑ j : J, g (e j)) = ∑ k ∈ S, g k := by
    symm
    exact Finset.sum_image (packingKey_injective y i hδ hpair).injOn
  have hfinite_lt : (∑ k ∈ S, g k) < ∑' k, g k := by
    have hproper : (∑ k ∈ S, g k) < ∑ k ∈ insert missing S, g k := by
      rw [Finset.sum_insert hmissing]
      linarith
    exact hproper.trans_le ((hasSum_packingMajorant δ).summable.sum_le_tsum
      (insert missing S) (by
        intro k hk
        cases k <;>
          simp only [g, packingMajorant, Sum.elim_inl, Sum.elim_inr] <;> positivity))
  calc
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) = ∑ j : J, f j := by
      change (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) =
        ∑ j : {j // j ≠ i}, (dist (y i) (y j) ^ 2)⁻¹
      exact Finset.sum_subtype (p := fun j => j ≠ i)
        (Finset.univ.erase i) (fun j => by simp)
        (fun j => (dist (y i) (y j) ^ 2)⁻¹)
    _ ≤ ∑ j : J, g (e j) := hsum_le
    _ = ∑ k ∈ S, g k := hreindex
    _ < ∑' k, g k := hfinite_lt
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := (hasSum_packingMajorant δ).tsum_eq

theorem sum_inv_sq_circle_dist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) ≤
      Real.pi ^ 2 / (3 * δ ^ 2) :=
  (sum_inv_sq_circle_dist_lt y hδ hsep i).le

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

noncomputable def cosecantPi (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x))⁻¹

theorem cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
  have hderiv (y : ℝ) :
      deriv f y = Real.sin y - (y - y ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro y hy
    rw [hderiv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hy))
  have h := hmono (by simp) ht ht
  norm_num [f] at h
  linarith

theorem sq_mul_one_add_two_mul_abs_cos_le_three_mul_sin_sq {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 2) :
    t ^ 2 * (1 + 2 * |Real.cos t|) ≤ 3 * Real.sin t ^ 2 := by
  have hcos0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcos0]
  have hcos := cos_le_quartic ht0
  have hsin := Real.sin_ge_sub_cube ht0
  have hsin0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      (ht.trans (by linarith [Real.pi_pos]))
  have ht_two : t ≤ 2 := by linarith [Real.pi_lt_four]
  have hpoly0 : 0 ≤ t - t ^ 3 / 6 := by
    nlinarith [sq_nonneg t, mul_self_le_mul_self ht0 ht_two]
  have hsq : (t - t ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg t]

theorem abs_sin_pi_eq_sin_pi_norm (x : ℝ) :
    |Real.sin (Real.pi * x)| =
      Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have hzle : |Real.pi * z| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round x
    nlinarith [Real.pi_pos]
  have hlocal : |Real.sin (Real.pi * z)| = Real.sin (Real.pi * |z|) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hzle]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hshift := Real.sin_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  rw [abs_mul, abs_neg_one_zpow, one_mul] at habs
  rw [← habs, hlocal, hzabs]

theorem abs_cos_pi_eq_cos_pi_norm (x : ℝ) :
    |Real.cos (Real.pi * x)| =
      Real.cos (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have htheta : Real.pi * |z| ≤ Real.pi / 2 := by
    have := abs_sub_round x
    dsimp [z]
    nlinarith [Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos (Real.pi * |z|) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by
        have : 0 ≤ Real.pi * |z| := by positivity
        linarith [Real.pi_pos]) htheta
  have hlocal : |Real.cos (Real.pi * z)| = Real.cos (Real.pi * |z|) := by
    rw [← Real.cos_abs]
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hcos0]
  have hshift := Real.cos_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  rw [abs_mul, abs_neg_one_zpow, one_mul] at habs
  rw [← habs, hlocal, hzabs]

theorem cosecantPi_sq_mul_one_add_two_abs_cos_le
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  let d : ℝ := ‖(x : UnitAddCircle)‖
  let t : ℝ := Real.pi * d
  have hd0 : 0 < d := norm_pos_iff.mpr hx
  have hdhalf : d ≤ 1 / 2 := by
    simpa [d] using
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
        (x := (x : UnitAddCircle)))
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  have htrig := sq_mul_one_add_two_mul_abs_cos_le_three_mul_sin_sq ht0 ht
  have hcost0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcost0] at htrig
  have hsinequal : |Real.sin (Real.pi * x)| = Real.sin t := by
    simpa [t, d] using abs_sin_pi_eq_sin_pi_norm x
  have hcosequal : |Real.cos (Real.pi * x)| = Real.cos t := by
    simpa [t, d] using abs_cos_pi_eq_cos_pi_norm x
  have hpi : 0 < Real.pi := Real.pi_pos
  change cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
    3 / (Real.pi ^ 2 * d ^ 2)
  rw [hcosequal]
  simp only [cosecantPi]
  rw [← sq_abs (Real.sin (Real.pi * x))⁻¹, abs_inv, hsinequal]
  rw [inv_pow, inv_mul_eq_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hsinpos)
    (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_pos hd0))]
  dsimp [t] at htrig
  nlinarith

theorem cosecant_cotangent_majorant
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 +
        2 * |Real.cot (Real.pi * x) * cosecantPi x| ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  have hfactor := cosecantPi_sq_mul_one_add_two_abs_cos_le x hx
  convert hfactor using 1
  rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  simp only [cosecantPi]
  rw [abs_mul, abs_mul, mul_assoc, abs_mul_abs_self]
  ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate
open Finset Matrix

noncomputable def cosecantBilinearForm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    u r * star (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def cosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun r s =>
  if r = s then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

noncomputable def hermitianCosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ :=
  Complex.I • cosecantKernel x

noncomputable def incomingCosecantSum (x : ι → ℝ) (u : ι → ℂ) (s : ι) : ℂ :=
  ∑ r ∈ Finset.univ.erase s,
    u r * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

omit [Fintype ι] in
theorem cosecantKernel_diag (x : ι → ℝ) (r : ι) : cosecantKernel x r r = 0 := by
  simp [cosecantKernel]

omit [Fintype ι] in
theorem cosecantKernel_swap (x : ι → ℝ) (r s : ι) :
    cosecantKernel x s r = -cosecantKernel x r s := by
  by_cases hrs : r = s
  · subst s
    simp [cosecantKernel]
  · rw [cosecantKernel, cosecantKernel, if_neg hrs, if_neg (Ne.symm hrs)]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
    norm_cast

omit [Fintype ι] in
theorem star_cosecantKernel (x : ι → ℝ) (r s : ι) :
    star (cosecantKernel x r s) = cosecantKernel x r s := by
  unfold cosecantKernel
  split_ifs
  · exact star_zero ℂ
  · exact Complex.conj_ofReal _

omit [Fintype ι] in
theorem hermitianCosecantKernel_isHermitian (x : ι → ℝ) :
    (hermitianCosecantKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro r s
  change star (Complex.I * (cosecantKernel x) s r) =
    Complex.I * (cosecantKernel x) r s
  rw [star_mul', star_cosecantKernel, cosecantKernel_swap x r s,
    Complex.star_def, Complex.conj_I, neg_mul_neg]

theorem incomingCosecantSum_eq_neg_mulVec (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    incomingCosecantSum x u s = -(cosecantKernel x *ᵥ u) s := by
  have hdiag : (cosecantKernel x) s s * u s = 0 := by
    rw [cosecantKernel_diag, zero_mul]
  have hsum :
      ∑ i ∈ Finset.univ.erase s, (cosecantKernel x) s i * u i =
        ∑ i, (cosecantKernel x) s i * u i :=
    Finset.sum_erase Finset.univ hdiag
  rw [incomingCosecantSum, mulVec, dotProduct, ← hsum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [show (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) =
      (cosecantKernel x) r s by simp [cosecantKernel, hrs]]
  rw [cosecantKernel_swap]
  ring

theorem incomingCosecantSum_of_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : hermitianCosecantKernel x *ᵥ u = (μ : ℂ) • u) (s : ι) :
    incomingCosecantSum x u s = Complex.I * μ * u s := by
  have hs := congr_fun hu s
  rw [incomingCosecantSum_eq_neg_mulVec]
  have hs' : Complex.I * (cosecantKernel x *ᵥ u) s = (μ : ℂ) * u s := by
    simpa only [hermitianCosecantKernel, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      using hs
  calc
    -(cosecantKernel x *ᵥ u) s =
        Complex.I * (Complex.I * (cosecantKernel x *ᵥ u) s) := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    _ = Complex.I * ((μ : ℂ) * u s) := by rw [hs']
    _ = Complex.I * μ * u s := by ring

theorem cosecantBilinearForm_eq_sum_star_mul_incomingCosecantSum
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u = ∑ s, star (u s) * incomingCosecantSum x u s := by
  rw [cosecantBilinearForm, Finset.sum_comm'
    (s := Finset.univ) (t := fun r : ι => Finset.univ.erase r)
    (t' := Finset.univ) (s' := fun s : ι => Finset.univ.erase s)
    (fun r s => by simp [ne_comm])]
  simp_rw [incomingCosecantSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro r hr
  ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq ι] in
theorem norm_inner_apply_le_of_orthonormal_eigenbasis
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hT : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {C : ℝ} (hμ : ∀ i, |μ i| ≤ C) (u : E) :
    ‖inner ℂ u (T u)‖ ≤ C * ‖u‖ ^ 2 := by
  let a : ι → ℂ := fun i => (b.repr u).ofLp i
  have hu : ∑ i, a i • b i = u := b.sum_repr u
  have hTu : T u = ∑ i, ((μ i : ℂ) * a i) • b i := by
    rw [← hu, map_sum]
    simp only [map_smul, hT, smul_smul, mul_comm]
  have hinner :
      inner ℂ u (T u) = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
    rw [hTu, ← hu, sum_inner]
    simp only [inner_smul_left, b.orthonormal.inner_right_fintype, Complex.star_def]
  have hnorm : ∑ i, ‖a i‖ ^ 2 = ‖u‖ ^ 2 := by
    change (∑ i, ‖(b.repr u).ofLp i‖ ^ 2) = ‖u‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (b.repr u)]
    rw [b.repr.norm_map]
  rw [hinner, ← hnorm, Finset.mul_sum]
  apply norm_sum_le_of_le
  intro i _hi
  rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [hμ i, norm_nonneg (a i)]

theorem norm_star_dotProduct_mulVec_le_of_eigenvalues
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {C : ℝ} (hμ : ∀ i, |hA.eigenvalues i| ≤ C)
    (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hbound := norm_inner_apply_le_of_orthonormal_eigenbasis
    (ι := ι) (E := EuclideanSpace ℂ ι) ((Matrix.toLpLin 2 2) A)
    hA.eigenvectorBasis hA.eigenvalues
    (fun i => by
      rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
      rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
    hμ U
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hbound
  change ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2
  simpa only [U, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
    PiLp.norm_sq_eq_of_L2, dotProduct_comm] using hbound

theorem cosecantBilinearForm_eq_I_mul_hermitianForm
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u =
      Complex.I * (star u ⬝ᵥ (hermitianCosecantKernel x *ᵥ u)) := by
  rw [cosecantBilinearForm_eq_sum_star_mul_incomingCosecantSum, dotProduct]
  simp_rw [incomingCosecantSum_eq_neg_mulVec]
  rw [hermitianCosecantKernel, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [mul_left_comm Complex.I (star (u s)), ← mul_assoc Complex.I Complex.I,
    Complex.I_mul_I, neg_one_mul]

theorem norm_cosecantBilinearForm_le_of_eigenvalue_sq_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (heigen : ∀ i,
      (hermitianCosecantKernel_isHermitian x).eigenvalues i ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  have hC : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
  have habs : ∀ i,
      |(hermitianCosecantKernel_isHermitian x).eigenvalues i| ≤ δ⁻¹ := by
    intro i
    exact abs_le_of_sq_le_sq (heigen i) hC
  rw [cosecantBilinearForm_eq_I_mul_hermitianForm, norm_mul, Complex.norm_I,
    one_mul]
  exact norm_star_dotProduct_mulVec_le_of_eigenvalues
    (hermitianCosecantKernel x) (hermitianCosecantKernel_isHermitian x)
    habs u

theorem norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ (μ : ℝ) (v : ι → ℂ),
      (∀ s, incomingCosecantSum x v s = Complex.I * μ * v s) →
      (∑ r, ‖v r‖ ^ 2) = 1 → μ ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_eigenvalue_sq_le x hδ
  intro i
  let hH := hermitianCosecantKernel_isHermitian x
  let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv : hermitianCosecantKernel x *ᵥ v =
      (hH.eigenvalues i : ℂ) • v := by
    have heig := hH.mulVec_eigenvectorBasis i
    change hermitianCosecantKernel x *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp
    rw [heig]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  apply hanalytic (hH.eigenvalues i) v
  · exact fun s => incomingCosecantSum_of_eigenvector x v (hH.eigenvalues i) hv s
  · have hvnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hsquare := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (hH.eigenvectorBasis i)
    simpa only [v, hvnorm, one_pow] using hsquare.symm

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def conjugateCosecantRow (x : ι → ℝ) (u : ι → ℂ) (r : ι) : ℂ :=
  ∑ s ∈ Finset.univ.erase r,
    star (u s) * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

noncomputable def montgomeryVaughanS1 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    star (u s) * u s *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) ^ 2

noncomputable def montgomeryVaughanS2 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)

theorem cauchyEnergy_eq_S1_add_S2 (x : ι → ℝ) (u : ι → ℂ) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) =
      montgomeryVaughanS1 x u + montgomeryVaughanS2 x u := by
  rw [montgomeryVaughanS1, montgomeryVaughanS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  rw [conjugateCosecantRow, Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  simp_rw [starRingEnd_apply, star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  rw [← Finset.sum_erase_add (Finset.univ.erase r)
    (fun t =>
      star (u s) *
        ↑(Real.sin (Real.pi * (x r - x s)))⁻¹ *
        (u t * ↑(Real.sin (Real.pi * (x r - x t)))⁻¹)) hs]
  ring_nf

theorem offDiagonal_sum_comm (f : ι → ι → ℂ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s :=
  Finset.sum_comm' fun _ _ => by simp [ne_comm]

omit [Fintype ι] in
theorem offDiagonal_sum_comm_on (S : Finset ι) (f : ι → ι → ℂ) :
    (∑ s ∈ S, ∑ r ∈ S.erase s, f s r) =
      ∑ r ∈ S, ∑ s ∈ S.erase r, f s r :=
  Finset.sum_comm' fun s r => by
    simp only [Finset.mem_erase, and_assoc, and_left_comm, ne_comm]

noncomputable def cotangentPiDiff (x : ι → ℝ) (r s : ι) : ℝ :=
  Real.cos (Real.pi * (x r - x s)) *
    (Real.sin (Real.pi * (x r - x s)))⁻¹

noncomputable def montgomeryVaughanA (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)

noncomputable def montgomeryVaughanB (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)

theorem montgomeryVaughanS2_eq_A_sub_B
    (x : ι → ℝ) (u : ι → ℂ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))) :
    montgomeryVaughanS2 x u =
      montgomeryVaughanA x u - montgomeryVaughanB x u := by
  rw [montgomeryVaughanS2, montgomeryVaughanA, montgomeryVaughanB,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  have hts : t ≠ s := Finset.ne_of_mem_erase ht
  have hi := htrig r s t hrs (Ne.symm htr) (Ne.symm hts)
  simpa only [mul_assoc, mul_sub] using
    congrArg (fun z : ℂ => star (u s) * u t * z) hi

omit [Fintype ι] [DecidableEq ι] in
theorem cotangentPiDiff_swap (x : ι → ℝ) (r s : ι) :
    cotangentPiDiff x s r = -cotangentPiDiff x r s := by
  rw [cotangentPiDiff, cotangentPiDiff]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.cos_neg,
    Real.sin_neg, inv_neg]
  ring

theorem sum_reverse_cosecant_eq_neg_incomingCosecantSum (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      u r * (((Real.sin (Real.pi * (x s - x r)))⁻¹ : ℝ) : ℂ)) =
      -incomingCosecantSum x u s := by
  rw [incomingCosecantSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
  rw [Complex.ofReal_neg]
  ring

noncomputable def montgomeryVaughanS3 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)

noncomputable def montgomeryVaughanS4 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r t : ℂ)

noncomputable def montgomeryVaughanS5 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)

noncomputable def cscCotangentKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun s r =>
  if s = r then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (cotangentPiDiff x r s : ℂ)

omit [Fintype ι] in
theorem cscCotangentKernel_isHermitian (x : ι → ℝ) :
    (cscCotangentKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro s r
  by_cases hsr : s = r
  · subst r
    simp [cscCotangentKernel]
  · rw [cscCotangentKernel, cscCotangentKernel, if_neg hsr,
      if_neg (Ne.symm hsr)]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
      cotangentPiDiff_swap]
    push_cast
    ring

theorem montgomeryVaughanS5_eq_star_dotProduct_mulVec
    (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = star u ⬝ᵥ (cscCotangentKernel x *ᵥ u) := by
  rw [montgomeryVaughanS5, dotProduct]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro s hs
  have hdiag : (cscCotangentKernel x) s s * u s = 0 := by
    simp [cscCotangentKernel]
  have hsum :
      ∑ r ∈ Finset.univ.erase s, (cscCotangentKernel x) s r * u r =
        ∑ r, (cscCotangentKernel x) s r * u r :=
    Finset.sum_erase Finset.univ hdiag
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [cscCotangentKernel, if_neg (Ne.symm hrs)]
  rw [Pi.star_apply]
  ring

theorem montgomeryVaughanS5_im (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).im = 0 := by
  rw [montgomeryVaughanS5_eq_star_dotProduct_mulVec]
  exact (cscCotangentKernel_isHermitian x).im_star_dotProduct_mulVec_self u

theorem montgomeryVaughanS5_row_first (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        star (u s) * u r *
          (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) := by
  rw [montgomeryVaughanS5]
  exact offDiagonal_sum_comm (fun r s =>
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ))

theorem montgomeryVaughanS5_same_orientation (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        star (u r) * u t *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) := by
  rw [montgomeryVaughanS5]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  rw [show x t - x r = -(x r - x t) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg, cotangentPiDiff_swap, Complex.ofReal_neg]
  ring

theorem montgomeryVaughanS3_eq_A_sub_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS3 x u =
      montgomeryVaughanA x u - montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS3, offDiagonal_sum_comm]
  rw [montgomeryVaughanA, montgomeryVaughanS5_row_first,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hsr : s ≠ r := Finset.ne_of_mem_erase hs
  have hrmem : r ∈ Finset.univ.erase s := by simp [Ne.symm hsr]
  rw [← Finset.sum_erase_add (Finset.univ.erase s)
    (fun t =>
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)) hrmem]
  rw [Finset.erase_right_comm]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg]
  ring

theorem montgomeryVaughanS4_eq_B_add_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS4 x u =
      montgomeryVaughanB x u + montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS4, offDiagonal_sum_comm]
  rw [montgomeryVaughanB, montgomeryVaughanS5_same_orientation]
  conv_rhs => arg 1; arg 2; intro r; rw [offDiagonal_sum_comm_on]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have htr : t ≠ r := Finset.ne_of_mem_erase ht
  have hrmem : r ∈ Finset.univ.erase t := by simp [Ne.symm htr]
  rw [← Finset.sum_erase_add (Finset.univ.erase t)
    (fun s =>
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)) hrmem]
  rw [Finset.erase_right_comm]

theorem montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5
    (x : ι → ℝ) (u : ι → ℂ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))) :
    montgomeryVaughanS2 x u =
      montgomeryVaughanS3 x u - montgomeryVaughanS4 x u +
        2 * montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS2_eq_A_sub_B x u htrig]
  have h3 := montgomeryVaughanS3_eq_A_sub_S5 x u
  have h4 := montgomeryVaughanS4_eq_B_add_S5 x u
  linear_combination -h3 + h4

theorem montgomeryVaughanS5_eq_ofReal_re (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = ((montgomeryVaughanS5 x u).re : ℂ) :=
  Complex.ext rfl (montgomeryVaughanS5_im x u)

noncomputable def cotangentWeightedDiagonal (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u s * (cotangentPiDiff x r s : ℂ)

theorem montgomeryVaughanS3_eq_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS3, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc (star (u s))]
  rw [← Finset.mul_sum, sum_reverse_cosecant_eq_neg_incomingCosecantSum, hu]
  ring

theorem montgomeryVaughanS4_eq_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS4 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS4, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hconj :
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) =
        -Complex.I * μ * star (u t) := by
    have hstar := congrArg star (hu t)
    rw [incomingCosecantSum] at hstar
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.conj_I] at hstar
    simpa only [Complex.star_def] using hstar
  rw [← Finset.sum_mul]
  simp_rw [mul_right_comm _ (u t)]
  rw [← Finset.sum_mul, hconj]
  ring

theorem montgomeryVaughanS3_eq_S4_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u = montgomeryVaughanS4 x u := by
  rw [montgomeryVaughanS3_eq_of_cosecant_eigenvector x u μ hu,
    montgomeryVaughanS4_eq_of_cosecant_eigenvector x u μ hu]

theorem montgomeryVaughanS2_eq_two_re_S5_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)))
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS2 x u =
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5 x u htrig,
    montgomeryVaughanS3_eq_S4_of_cosecant_eigenvector x u μ hu, sub_self, zero_add]
  exact congrArg (fun z : ℂ => 2 * z) (montgomeryVaughanS5_eq_ofReal_re x u)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem conjugateCosecantRow_of_cosecant_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s) (r : ι) :
    conjugateCosecantRow x u r = Complex.I * μ * star (u r) := by
  have hstar := congrArg star (sum_reverse_cosecant_eq_neg_incomingCosecantSum x u r)
  simp only [map_sum, map_mul, Complex.conj_ofReal, map_neg, Complex.star_def] at hstar
  rw [hu] at hstar
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal] at hstar
  rw [conjugateCosecantRow]
  change (∑ s ∈ Finset.univ.erase r,
    (starRingEnd ℂ) (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)) =
    Complex.I * μ * (starRingEnd ℂ) (u r)
  calc
    _ = -(-Complex.I * μ * (starRingEnd ℂ) (u r)) := hstar
    _ = Complex.I * μ * (starRingEnd ℂ) (u r) := by ring

theorem cauchyEnergy_eq_eigenvalue_sq
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) = (μ ^ 2 : ℂ) := by
  have hsquare (r : ι) :
      Complex.normSq (Complex.I * (μ : ℂ) * star (u r)) = μ ^ 2 * ‖u r‖ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq]
    simp only [one_mul, pow_two]
  simp_rw [conjugateCosecantRow_of_cosecant_eigenvector x u μ hu, hsquare]
  have hnormC : (∑ r, (‖u r‖ : ℂ) ^ 2) = 1 := by
    exact_mod_cast hnorm
  push_cast
  rw [← Finset.mul_sum, hnormC]
  norm_num

theorem eigenvalue_sq_eq_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)))
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (μ ^ 2 : ℂ) = montgomeryVaughanS1 x u +
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [← cauchyEnergy_eq_eigenvalue_sq x u μ hu hnorm,
    cauchyEnergy_eq_S1_add_S2,
    montgomeryVaughanS2_eq_two_re_S5_of_cosecant_eigenvector x u μ htrig hu]

theorem eigenvalue_sq_eq_re_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)))
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 = (montgomeryVaughanS1 x u).re +
      2 * (montgomeryVaughanS5 x u).re := by
  have h := congrArg Complex.re
    (eigenvalue_sq_eq_S1_add_two_re_S5 x u μ htrig hu hnorm)
  norm_num [pow_two, Complex.mul_re] at h
  simpa [pow_two] using h

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (a : ℝ)
    (ha : (a : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * a) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ha
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hna : (n : ℝ) = a := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hna

theorem quotientDiff_ne_zero
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    ((x r - x s : ℝ) : UnitAddCircle) ≠ 0 := by
  change (x r : UnitAddCircle) - (x s : UnitAddCircle) ≠ 0
  exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))

theorem cosecantCotangentIdentity_of_separated
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle)) :
    ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ)) := by
  intro r s t hrs hrt hst
  have hrs0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x s)
    (quotientDiff_ne_zero x hδ hsep hrs)
  have hrt0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x t)
    (quotientDiff_ne_zero x hδ hsep hrt)
  have hst0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x s - x t)
    (quotientDiff_ne_zero x hδ hsep hst)
  norm_cast
  dsimp [cotangentPiDiff]
  field_simp
  rw [show Real.pi * (x s - x t) =
    Real.pi * (x r - x t) - Real.pi * (x r - x s) by ring, Real.sin_sub]
  ring

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def cscCotangentWeight (x : ι → ℝ) (r s : ι) : ℝ :=
  |cotangentPiDiff x r s * cosecantPi (x r - x s)|

theorem sum_csc_sq_add_two_weight_le_inv_sq
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s)) ≤
      δ⁻¹ ^ 2 := by
  calc
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s)) ≤
        ∑ r ∈ Finset.univ.erase s,
          3 / (Real.pi ^ 2 *
            dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      simpa only [cscCotangentWeight, cotangentPiDiff,
        Real.cot_eq_cos_div_sin, div_eq_mul_inv, AddCircle.coe_sub, dist_eq_norm] using
        (cosecant_cotangent_majorant (x r - x s)
          (quotientDiff_ne_zero x hδ hsep (Finset.ne_of_mem_erase hr)))
    _ = (3 / Real.pi ^ 2) *
        ∑ r ∈ Finset.univ.erase s,
          (dist (x s : UnitAddCircle) (x r : UnitAddCircle) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [dist_comm (x s : UnitAddCircle) (x r : UnitAddCircle)]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact sum_inv_sq_circle_dist_le
          (fun r => (x r : UnitAddCircle)) hδ hsep s
      · positivity
    _ = δ⁻¹ ^ 2 := by
      field_simp [ne_of_gt Real.pi_pos, hδ.ne']

theorem montgomeryVaughanS5_re_le (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).re ≤
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s := by
  rw [montgomeryVaughanS5, Complex.re_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro r hr
  apply (Complex.re_le_norm _).trans_eq
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  rw [cscCotangentWeight, cosecantPi, cotangentPiDiff, abs_mul]
  simp only [abs_mul]
  ring

theorem two_mul_sum_norm_mul_norm_weight_le
    (x : ι → ℝ) (u : ι → ℂ) :
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cscCotangentWeight x r s) := by
  let D := ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * cscCotangentWeight x r s
  have hyoung :
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * cscCotangentWeight x r s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    calc
      2 * (‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) =
          (2 * ‖u s‖ * ‖u r‖) * cscCotangentWeight x r s := by ring
      _ ≤ (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * cscCotangentWeight x r s :=
        mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
  have hswap :
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * cscCotangentWeight x r s) = D := by
    calc
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * cscCotangentWeight x r s) =
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            ‖u r‖ ^ 2 * cscCotangentWeight x r s :=
        Finset.sum_comm' fun _ _ => by simp [ne_comm]
      _ = D := by
        dsimp [D]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro s hs
        congr 1
        rw [cscCotangentWeight, cscCotangentWeight, cotangentPiDiff_swap,
          show x s - x r = -(x r - x s) by ring,
          cosecantPi, cosecantPi, mul_neg, Real.sin_neg, inv_neg]
        congr 1
        ring
  calc
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * cscCotangentWeight x r s := hyoung
    _ = D + D := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hswap]
    _ = 2 * D := by ring
    _ = 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cscCotangentWeight x r s) := rfl

theorem montgomeryVaughan_energy_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
      δ⁻¹ ^ 2 := by
  have hS1 : (montgomeryVaughanS1 x u).re =
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
    calc
      _ = ∑ r, ∑ s ∈ Finset.univ.erase r,
          ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
        rw [montgomeryVaughanS1, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [show star (u s) * u s = (‖u s‖ ^ 2 : ℂ) by
          exact RCLike.conj_mul (u s)]
        rw [cosecantPi]
        norm_cast
      _ = _ := Finset.sum_comm' fun _ _ => by simp [ne_comm]
  have hS5 : 2 * (montgomeryVaughanS5 x u).re ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cscCotangentWeight x r s) := by
    calc
      2 * (montgomeryVaughanS5 x u).re ≤
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ * ‖u r‖ * cscCotangentWeight x r s) :=
        mul_le_mul_of_nonneg_left (montgomeryVaughanS5_re_le x u) (by norm_num)
      _ ≤ 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 * cscCotangentWeight x r s) :=
        two_mul_sum_norm_mul_norm_weight_le x u
  calc
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
        (montgomeryVaughanS1 x u).re +
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ ^ 2 * cscCotangentWeight x r s) :=
      add_le_add_right hS5 _
    _ = ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 *
          (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s) := by
      rw [hS1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      ring_nf
    _ ≤ ∑ s, ‖u s‖ ^ 2 * δ⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        (∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 *
            (cosecantPi (x r - x s) ^ 2 + 2 * cscCotangentWeight x r s)) =
            ‖u s‖ ^ 2 *
              ∑ r ∈ Finset.univ.erase s,
                (cosecantPi (x r - x s) ^ 2 +
                  2 * cscCotangentWeight x r s) := by
          rw [Finset.mul_sum]
        _ ≤ ‖u s‖ ^ 2 * δ⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_csc_sq_add_two_weight_le_inv_sq x hδ hsep s)
            (sq_nonneg ‖u s‖)
    _ = δ⁻¹ ^ 2 := by
      rw [← Finset.sum_mul, hnorm, one_mul]

theorem normalizedEigenvalue_sq_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, incomingCosecantSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 ≤ δ⁻¹ ^ 2 := by
  rw [eigenvalue_sq_eq_re_S1_add_two_re_S5 x u μ
    (cosecantCotangentIdentity_of_separated x hδ hsep) hu hnorm]
  exact montgomeryVaughan_energy_le x hδ hsep u hnorm

theorem norm_cosecantBilinearForm_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate x hδ
  intro μ v hv hnorm
  exact normalizedEigenvalue_sq_le_of_separated x hδ hsep v μ hv hnorm

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem norm_cosecantBilinearForm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ r, ‖u r‖ ^ 2 :=
  norm_cosecantBilinearForm_le_of_separated x hδ hsep u

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate
variable {ι : Type*} {κ : Type*}

def transposeSum
    (s : Finset ι) (C : ι → κ → ℂ) (v : ι → ℂ) (n : κ) : ℂ :=
  ∑ r ∈ s, C r n * v r

def matrixSum
    (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) (r : ι) : ℂ :=
  ∑ n ∈ t, C r n * w n

theorem finite_transpose_l2_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : ι → κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hdual : ∀ v : ι → ℂ,
      (∑ n, ‖∑ r, C r n * v r‖ ^ 2) ≤
        A * ∑ r, ‖v r‖ ^ 2)
    (w : κ → ℂ) :
    (∑ r, ‖∑ n, C r n * w n‖ ^ 2) ≤
      A * ∑ n, ‖w n‖ ^ 2 := by
  let z : ι → ℂ := matrixSum Finset.univ C w
  let v : ι → ℂ := fun r => star (z r)
  let L : ℝ := ∑ r, ‖z r‖ ^ 2
  let W : ℝ := ∑ n, ‖w n‖ ^ 2
  let R : ℝ := ∑ n, ‖transposeSum Finset.univ C v n‖ ^ 2
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : (L : ℂ) = ∑ n, w n * transposeSum Finset.univ C v n := by
    dsimp only [L, v, z, transposeSum]
    calc
      _ = ∑ r, star (matrixSum Finset.univ C w r) *
          matrixSum Finset.univ C w r := by
        simp only [Complex.ofReal_sum, Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      _ = _ := by
        unfold matrixSum
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_comm, mul_assoc]
  have hcs : L ^ 2 ≤ W * R := by
    calc
      L ^ 2 = ‖(L : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg hL]
      _ = ‖∑ n, w n * transposeSum Finset.univ C v n‖ ^ 2 := by rw [hpair]
      _ ≤ (∑ n, ‖w n‖ * ‖transposeSum Finset.univ C v n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (by
            simpa only [norm_mul] using norm_sum_le Finset.univ
              (fun n => w n * transposeSum Finset.univ C v n)) 2
      _ ≤ W * R :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun n => ‖w n‖) (fun n => ‖transposeSum Finset.univ C v n‖)
  have hR : R ≤ A * L := by
    simpa only [R, transposeSum, L, v, norm_star] using hdual v
  have hsq : L ^ 2 ≤ (A * W) * L := by
    calc
      L ^ 2 ≤ W * R := hcs
      _ ≤ W * (A * L) := mul_le_mul_of_nonneg_left hR hW
      _ = (A * W) * L := by ring
  have hmain : L ≤ A * W := by
    rcases hL.eq_or_lt with hLzero | hLpos
    · rw [← hLzero]
      exact mul_nonneg hA hW
    · rw [← mul_le_mul_iff_right₀ hLpos]
      simpa only [pow_two, mul_assoc, mul_comm] using hsq
  dsimp only [L, W, z, matrixSum] at hmain
  exact hmain

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem phase_half_denominator (t : ℝ) :
    (1 - (Real.fourierChar t : ℂ)) * Complex.I =
      2 * (Real.fourierChar (t / 2) : ℂ) * (Real.sin (Real.pi * t) : ℂ) := by
  have hdouble :
      (Real.fourierChar t : ℂ) =
        (Real.fourierChar (t / 2) : ℂ) * (Real.fourierChar (t / 2) : ℂ) := by
    simpa only [show t / 2 + t / 2 = t by ring, Circle.coe_mul] using
      congrArg (fun z : Circle ↦ (z : ℂ))
        (AddChar.map_add_eq_mul Real.fourierChar (t / 2) (t / 2))
  rw [hdouble]
  have hhalf :
      (Real.fourierChar (t / 2) : ℂ) =
        Complex.exp (Real.pi * Complex.I * t) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  rw [hhalf, Complex.ofReal_sin]
  rw [show ((Real.pi * t : ℝ) : ℂ) =
      (Real.pi : ℂ) * (t : ℂ) by push_cast; rfl]
  change (1 - Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (Real.pi * Complex.I * t)) * Complex.I =
    2 * Complex.exp (Real.pi * Complex.I * t) *
      (Complex.sin (Real.pi * t) : ℂ)
  rw [Complex.sin]
  have hcancel :
      Complex.exp (Real.pi * Complex.I * t) *
          Complex.exp (-(Real.pi * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add]
    simp
  ring_nf
  rw [show Complex.I * Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (-(Real.pi * Complex.I * t)) = Complex.I by
        rw [mul_assoc, hcancel, mul_one]]

theorem phase_ne_one_of_unitAddCircle_ne_zero (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) : (Real.fourierChar t : ℂ) ≠ 1 := by
  intro hphase
  apply ht
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa [AddCircle.toCircle_apply_mk, Real.fourierChar_apply'] using hphase

theorem sum_phase_Ioc (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      (Real.fourierChar ((n : ℝ) * t) : ℂ)) =
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
        ((1 - (Real.fourierChar ((N : ℝ) * t) : ℂ)) / (1 - (Real.fourierChar t : ℂ))) := by
  have hpow (n : ℕ) :
      (Real.fourierChar ((n : ℝ) * t) : ℂ) = (Real.fourierChar t : ℂ) ^ n := by
    simpa only [nsmul_eq_mul, Circle.coe_pow] using
      congrArg (fun z : Circle ↦ (z : ℂ))
        (AddChar.map_nsmul_eq_pow Real.fourierChar n t)
  have hstart :
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) =
        (Real.fourierChar t : ℂ) ^ (m0 + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hpow (m0 + 1)
  simp_rw [hpow, hstart]
  rw [← Finset.Ico_add_one_add_one_eq_Ioc m0 (m0 + N),
    geom_sum_Ico' (phase_ne_one_of_unitAddCircle_ne_zero t ht) (by omega),
    show m0 + N + 1 = (m0 + 1) + N by omega,
    pow_add (Real.fourierChar t : ℂ) (m0 + 1) N]
  ring

theorem phase_one_half_split (a t : ℝ) :
    (Real.fourierChar ((a + 1) * t) : ℂ) =
      (Real.fourierChar ((a + 1 / 2) * t) : ℂ) * (Real.fourierChar (t / 2) : ℂ) := by
  rw [show (a + 1) * t = (a + 1 / 2) * t + t / 2 by ring,
    AddChar.map_add_eq_mul, Circle.coe_mul]

theorem half_phase_ratio {H Z s : ℂ}
    (hden : (1 - Z) * Complex.I = 2 * H * s)
    (hZ : Z ≠ 1) (hs : s ≠ 0) :
    H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ := by
  field_simp [sub_ne_zero.mpr hZ.symm, hs]
  linear_combination -hden

theorem sum_unitAddCircleAddChar_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      unitAddCircleAddChar (n • (t : UnitAddCircle))) =
      Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  have hchar (n : ℕ) :
      unitAddCircleAddChar (n • (t : UnitAddCircle)) =
        (Real.fourierChar ((n : ℝ) * t) : ℂ) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    change (AddCircle.toCircle (((n : ℝ) * t : ℝ) : UnitAddCircle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
    simp only [div_one]
  have hexp (x : ℝ) :
      (Real.fourierChar x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * x) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  simp_rw [hchar]
  rw [sum_phase_Ioc t ht m0 N]
  have hstart := phase_one_half_split (m0 : ℝ) t
  have hend :
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
          (Real.fourierChar ((N : ℝ) * t) : ℂ) =
        (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ) *
          (Real.fourierChar (t / 2) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul,
      show ((m0 : ℝ) + 1) * t + (N : ℝ) * t =
        (((m0 : ℝ) + (N : ℝ)) + 1) * t by ring]
    simpa only [Nat.cast_add] using phase_one_half_split ((m0 : ℝ) + (N : ℝ)) t
  have hnum :
      (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
          (1 - (Real.fourierChar ((N : ℝ) * t) : ℂ)) =
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
            (Real.fourierChar (t / 2) : ℂ) := by
    linear_combination hstart - hend
  have hratio :
      (Real.fourierChar (t / 2) : ℂ) * (1 - (Real.fourierChar t : ℂ))⁻¹ =
        (Complex.I / 2) * (Real.sin (Real.pi * t) : ℂ)⁻¹ :=
    half_phase_ratio (phase_half_denominator t)
      (phase_ne_one_of_unitAddCircle_ne_zero t ht)
      (Complex.ofReal_ne_zero.mpr
        (sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero t ht))
  calc
    (Real.fourierChar (((m0 : ℝ) + 1) * t) : ℂ) *
        ((1 - (Real.fourierChar ((N : ℝ) * t) : ℂ)) /
          (1 - (Real.fourierChar t : ℂ))) =
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
          ((Real.fourierChar (t / 2) : ℂ) *
            (1 - (Real.fourierChar t : ℂ))⁻¹) := by
      rw [div_eq_mul_inv, ← mul_assoc, hnum, mul_assoc]
    _ = (Complex.I / 2) *
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
          (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
      rw [hratio]
      ring
    _ = _ := by simp [hexp]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open scoped ComplexConjugate

theorem sum_phase_norm_sq_expand
    {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
  calc
    (((∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2 :
        ℝ) : ℂ)) =
        ∑ n ∈ S,
          (∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r) *
            star (∑ s, (Real.fourierChar ((n : ℝ) * y s) : ℂ) * v s) := by
      simp only [Complex.ofReal_sum, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    _ = ∑ n ∈ S, ∑ r, ∑ s,
          ((Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r) *
            star ((Real.fourierChar ((n : ℝ) * y s) : ℂ) * v s) := by
      simp only [Complex.star_def, map_sum, Finset.sum_mul_sum]
    _ = ∑ r, ∑ s,
          v r * star (v s) *
            ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul,
        Circle.coe_mul, star_mul', Circle.star_addChar]
      ring

theorem sum_phase_norm_sq_eq_diag_add_offDiagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) +
        ∑ r, ∑ s ∈ Finset.univ.erase r,
          v r * star (v s) *
            ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
  rw [sum_phase_norm_sq_expand S y v]
  calc
    (∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)) =
        ∑ r, (v r * star (v r) *
            ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y r)) : ℂ) +
          ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro r _
      exact (Finset.add_sum_erase Finset.univ
        (fun s => v r * star (v s) *
          ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ))
        (Finset.mem_univ r)).symm
    _ = ∑ r, (((S.card : ℝ) * ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun z : ℂ => z + _)
      apply Finset.sum_congr rfl
      intro r _
      simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one,
        Finset.sum_const, nsmul_one]
      simp only [Complex.star_def, RCLike.mul_conj]
      push_cast
      exact mul_comm _ _
    _ = (((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ) := by
      congr 1
      push_cast
      rw [Finset.mul_sum]

theorem sum_phase_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), (Real.fourierChar ((n : ℝ) * t) : ℂ)) =
      Complex.I / 2 *
        ((Real.fourierChar (((m0 : ℝ) + 1 / 2) * t) : ℂ) -
          (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t) : ℂ)) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  have hchar (n : ℕ) :
      unitAddCircleAddChar (n • (t : UnitAddCircle)) =
        (Real.fourierChar ((n : ℝ) * t) : ℂ) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    change (AddCircle.toCircle (((n : ℝ) * t : ℝ) : UnitAddCircle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
    simp only [div_one]
  have hexp (a : ℝ) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((a : ℂ) + 1 / 2) * (t : ℂ))) =
          (Real.fourierChar ((a + 1 / 2) * t) : ℂ) := by
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  simpa only [hchar, hexp] using
    sum_unitAddCircleAddChar_Ioc_eq_cosecant t ht m0 N

theorem offDiagonal_eq_endpoint_forms
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (v : ι → ℂ)
    (hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)) =
      Complex.I / 2 *
        (cosecantBilinearForm y
            (fun r => v r * (Real.fourierChar (((m0 : ℝ) + 1 / 2) * y r) : ℂ)) -
          cosecantBilinearForm y
            (fun r => v r *
              (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r) : ℂ))) := by
  rw [cosecantBilinearForm, cosecantBilinearForm]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  rw [sum_phase_Ioc_eq_cosecant (y r - y s) (hneq r s hrs)]
  simp only [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul,
    Circle.coe_mul, star_mul', Circle.star_addChar]
  ring

theorem norm_offDiagonal_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (v : ι → ℂ) (m0 N : ℕ) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)‖ ≤
      δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by
  have hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0 := by
    intro r s hrs
    rw [AddCircle.coe_sub]
    exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))
  rw [offDiagonal_eq_endpoint_forms y v hneq m0 N]
  let u₀ : ι → ℂ :=
    fun r => v r * (Real.fourierChar (((m0 : ℝ) + 1 / 2) * y r) : ℂ)
  let u₁ : ι → ℂ :=
    fun r => v r * (Real.fourierChar ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r) : ℂ)
  have h₀ := norm_cosecantBilinearForm_le y hδ hsep u₀
  have h₁ := norm_cosecantBilinearForm_le y hδ hsep u₁
  simp only [u₀, norm_mul, Circle.norm_coe, mul_one] at h₀
  simp only [u₁, norm_mul, Circle.norm_coe, mul_one] at h₁
  calc
    ‖Complex.I / 2 *
        (cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁)‖ =
        (1 / 2 : ℝ) *
          ‖cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁‖ := by
      rw [norm_mul, norm_div, Complex.norm_I]
      norm_num
    _ ≤ (1 / 2 : ℝ) *
        (‖cosecantBilinearForm y u₀‖ + ‖cosecantBilinearForm y u₁‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
        (δ⁻¹ * ∑ r, ‖v r‖ ^ 2 + δ⁻¹ * ∑ r, ‖v r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (by norm_num)
    _ = δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by ring

theorem sum_phase_norm_sq_Ioc_le
    {ι : Type*} [Fintype ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (m0 N : ℕ) (v : ι → ℂ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
  classical
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let E : ℝ := ∑ r, ‖v r‖ ^ 2
  let O : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    v r * star (v s) *
      ∑ n ∈ S, (Real.fourierChar ((n : ℝ) * (y r - y s)) : ℂ)
  have hre' :
      (∑ n ∈ S, ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2) =
        (S.card : ℝ) * E + O.re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using
      congrArg Complex.re (sum_phase_norm_sq_eq_diag_add_offDiagonal S y v)
  have hcard : (S.card : ℝ) = N := by simp [S]
  have hO : ‖O‖ ≤ δ⁻¹ * E := norm_offDiagonal_le y hδ hsep v m0 N
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        ‖∑ r, (Real.fourierChar ((n : ℝ) * y r) : ℂ) * v r‖ ^ 2) =
        (N : ℝ) * E + O.re := by rw [hre', hcard]
    _ ≤ (N : ℝ) * E + δ⁻¹ * E :=
      add_le_add_right ((Complex.re_le_norm O).trans hO) _
    _ = ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
      dsimp only [E]
      ring

theorem sum_norm_sq_unitAddCircleAddChar_Ioc_le
    {ι : Type*} [Fintype ι]
    (x : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (x r) (x s))
    (m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ r, ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
      c n * unitAddCircleAddChar (n • x r)‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let y : ι → ℝ := fun r => AddCircle.equivIco 1 (0 : ℝ) (x r)
  let C : ι → {n : ℕ // n ∈ S} → ℂ :=
    fun r n => unitAddCircleAddChar (n.1 • x r)
  let w : {n : ℕ // n ∈ S} → ℂ := fun n => c n.1
  have hchar (r : ι) (n : ℕ) :
      unitAddCircleAddChar (n • x r) = (Real.fourierChar ((n : ℝ) * y r) : ℂ) := by
    calc
      _ = unitAddCircleAddChar (n • (y r : UnitAddCircle)) := by
        rw [show (y r : UnitAddCircle) = x r from AddCircle.coe_equivIco]
      _ = _ := by
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        change (AddCircle.toCircle (((n : ℝ) * y r : ℝ) : UnitAddCircle) : ℂ) = _
        rw [AddCircle.toCircle_apply_mk, Real.fourierChar_apply']
        simp only [div_one]
  have hsep' : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle) := by
    intro r s hrs
    simpa only [y, AddCircle.coe_equivIco] using hsep r s hrs
  have hA : 0 ≤ (N : ℝ) + δ⁻¹ :=
    add_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hδ.le)
  have hdual : ∀ v : ι → ℂ,
      (∑ n : {n : ℕ // n ∈ S}, ‖∑ r, C r n * v r‖ ^ 2) ≤
        ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
    intro v
    dsimp only [C]
    rw [Finset.sum_coe_sort S
      (fun n : ℕ => ‖∑ r, unitAddCircleAddChar (n • x r) * v r‖ ^ 2)]
    simpa only [S, hchar] using
      sum_phase_norm_sq_Ioc_le y hδ hsep' m0 N v
  have htranspose := finite_transpose_l2_bound C hA hdual w
  dsimp only [C, w] at htranspose
  have hinner (r : ι) :
      (∑ n : {n : ℕ // n ∈ S},
        unitAddCircleAddChar (n.1 • x r) * c n.1) =
        ∑ n ∈ S, unitAddCircleAddChar (n • x r) * c n :=
    Finset.sum_coe_sort S
      (fun n : ℕ => unitAddCircleAddChar (n • x r) * c n)
  simp_rw [hinner] at htranspose
  rw [Finset.sum_coe_sort S (fun n : ℕ => ‖c n‖ ^ 2)] at htranspose
  simpa only [S, mul_comm] using htranspose

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric

theorem sum_norm_sq_reducedFraction_stdAddChar_Ioc_le
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ z : reducedFractionIndices Q,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
        c n * ZMod.stdAddChar
          ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    have hempty : (Finset.univ : Finset (reducedFractionIndices 0)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z _hz
      have hq := z.1.2
      simp only [Finset.mem_Icc] at hq
      omega
    rw [hempty, Finset.sum_empty]
    positivity
  · have hQpos : (0 : ℝ) < Q := by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    have hdelta : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 :=
      div_pos zero_lt_one (sq_pos_of_pos hQpos)
    have hlarge := sum_norm_sq_unitAddCircleAddChar_Ioc_le
      (x := reducedFractionPoint)
      (δ := (1 : ℝ) / (Q : ℝ) ^ 2) hdelta
      (fun r s hrs => one_div_sq_le_dist_reducedFractionPoint hrs)
      m0 N c
    simp_rw [unitAddCircleAddChar_nsmul_reducedFractionPoint] at hlarge
    simpa only [inv_div, div_one] using hlarge

theorem sum_units_eq_sum_reduced
    (Q : ℕ) (f : reducedFractionIndices Q → ℝ) :
    (∑ q : positiveModuliUpTo Q, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩) =
      ∑ z : reducedFractionIndices Q, f z := by
  convert! (Fintype.sum_sigma f).symm using 1
  congr 1; ext z; simp

theorem sum_weighted_norm_sq_primitiveTwists_Ioc_le
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
            c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  have hfixed :
      (∑ q : positiveModuliUpTo Q,
        (q.1 : ℝ) / (Nat.totient q.1 : ℝ) *
          ∑ psi : primitiveCharacters q.1,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * psi.1 n‖ ^ 2) ≤
        ∑ q : positiveModuliUpTo Q,
          ∑ u : (ZMod q.1)ˣ,
            ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
              c n * ZMod.stdAddChar
                ((u : ZMod q.1) * (n : ZMod q.1))‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro q _hq
    exact weighted_sum_norm_sq_primitiveTwists_le_unitAdditiveSums
      (q := q.1) (Finset.Ioc m0 (m0 + N)) c
  have hlarge := sum_norm_sq_reducedFraction_stdAddChar_Ioc_le Q m0 N c
  rw [← sum_units_eq_sum_reduced] at hlarge
  rw [Finset.sum_coe_sort (Finset.Icc 1 Q)
    (fun q => (q : ℝ) / (Nat.totient q : ℝ) *
      ∑ psi : primitiveCharacters q,
        ‖∑ n ∈ Finset.Ioc m0 (m0 + N), c n * psi.1 n‖ ^ 2)] at hfixed
  have hIcc : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
    simpa only [Nat.zero_add] using Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) Q
  simpa only [hIcc] using hfixed.trans hlarge

theorem sum_weighted_norm_sq_primitiveTwists_subset_Ioc_le
    (Q m0 N : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc m0 (m0 + N)) (c : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (Nat.totient q : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ n ∈ s, c n * psi.1 n‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hlarge := sum_weighted_norm_sq_primitiveTwists_Ioc_le Q m0 N
    (fun n => if n ∈ s then c n else 0)
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hs] at hlarge
  simpa [apply_ite, Finset.inter_eq_right.mpr hs] using hlarge

theorem sum_weighted_norm_bilinear_primitiveTwists_subset_Ioc_le
    (Q m0 M n0 N : ℕ) (sm sn : Finset ℕ)
    (hm : sm ⊆ Finset.Ioc m0 (m0 + M))
    (hn : sn ⊆ Finset.Ioc n0 (n0 + N))
    (a b : ℕ → ℂ) :
    (∑ q ∈ Finset.Ioc 0 Q,
      (q : ℝ) / (q.totient : ℝ) *
        ∑ psi : primitiveCharacters q,
          ‖∑ m ∈ sm, ∑ n ∈ sn,
            a m * b n * psi.1 (m * n)‖) ≤
      Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
  let A : (q : ℕ) → primitiveCharacters q → ℂ := fun q psi =>
    ∑ m ∈ sm, a m * psi.1 m
  let B : (q : ℕ) → primitiveCharacters q → ℂ := fun q psi =>
    ∑ n ∈ sn, b n * psi.1 n
  have hcauchy := sum_weighted_norm_mul_primitiveTwists_le Q A B
  have hA := sum_weighted_norm_sq_primitiveTwists_subset_Ioc_le
    Q m0 M sm hm a
  have hB := sum_weighted_norm_sq_primitiveTwists_subset_Ioc_le
    Q n0 N sn hn b
  calc
    (∑ q ∈ Finset.Ioc 0 Q,
        (q : ℝ) / (q.totient : ℝ) *
          ∑ psi : primitiveCharacters q,
            ‖∑ m ∈ sm, ∑ n ∈ sn,
              a m * b n * psi.1 (m * n)‖) =
        ∑ q ∈ Finset.Ioc 0 Q,
          (q : ℝ) / (q.totient : ℝ) *
            ∑ psi : primitiveCharacters q, ‖A q psi * B q psi‖ := by
      simp only [A, B, Finset.sum_mul_sum, map_mul, mul_mul_mul_comm]
    _ ≤ Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖A q psi‖ ^ 2) *
        Real.sqrt
          (∑ q ∈ Finset.Ioc 0 Q,
            (q : ℝ) / (q.totient : ℝ) *
              ∑ psi : primitiveCharacters q, ‖B q psi‖ ^ 2) := hcauchy
    _ ≤ Real.sqrt
          (((M : ℝ) + (Q : ℝ) ^ 2) * ∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt
          (((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ sn, ‖b n‖ ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((M : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt ((N : ℝ) + (Q : ℝ) ^ 2) *
        Real.sqrt (∑ m ∈ sm, ‖a m‖ ^ 2) *
        Real.sqrt (∑ n ∈ sn, ‖b n‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (M : ℝ) + (Q : ℝ) ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (N : ℝ) + (Q : ℝ) ^ 2)]
      ring

end PrimeGap186
