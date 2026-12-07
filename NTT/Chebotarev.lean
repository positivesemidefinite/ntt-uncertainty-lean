import NTT.AdditiveMinor
import NTT.AdditiveKernel
import NTT.SparseMultiplicity

/-! Chebotarëv's Fourier-minor theorem, by reduction of a primitive kernel
vector modulo ζ−1 as in Frenkel's proof. -/

namespace NTT

open Polynomial NumberField

/-- All minors of a prime-order complex Fourier matrix are nonzero. -/
theorem chebotarev {q : ℕ} (hq : q.Prime) : ComplexFourierMinors q := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  intro k R C ω hω
  let K := IntermediateField.adjoin ℚ ({ω} : Set ℂ)
  have hi : IsIntegral ℚ ω := (hω.isIntegral hq.pos).tower_top
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField K := NumberField.of_module_finite ℚ K
  letI : IsCyclotomicExtension {q} ℚ K := by
    change IsCyclotomicExtension {q} ℚ (IntermediateField.adjoin ℚ {ω}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
    exact hω.adjoin_isCyclotomicExtension ℚ
  let z : K := ⟨ω, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ω)⟩
  have hz : IsPrimitiveRoot z q := hω.of_map_of_injective (f := K.subtype) Subtype.val_injective
  let I := Ideal.span ({hz.toInteger - 1} : Set (𝓞 K))
  letI : I.IsPrime := (Ideal.span_singleton_prime hz.zeta_sub_one_prime'.ne_zero).mpr hz.zeta_sub_one_prime'
  let φ := Ideal.Quotient.mk I
  have ker (a : 𝓞 K) : φ a = 0 ↔ (hz.toInteger - 1) ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  letI : CharP (𝓞 K ⧸ I) q := (CharP.charP_iff_prime_eq_zero hq).mpr <| by
    simpa [φ] using (ker q).mpr hz.toInteger_sub_one_dvd_prime'
  have H := fourier_minor_of_sparse_multiplicity R C hz.toInteger hz.toInteger_isPrimitiveRoot
    hz.zeta_sub_one_prime' φ ker (fun D => multiplicity_lt_support_card (q := q) D)
  let ψ : 𝓞 K →+* ℂ := (algebraMap K ℂ).comp (algebraMap (𝓞 K) K)
  have hψ : Function.Injective ψ := Subtype.val_injective.comp (FaithfulSMul.algebraMap_injective _ _)
  let M := Matrix.of fun i j => hz.toInteger ^ ((R i).val * (C j).val)
  have hM : ψ M.det ≠ 0 := fun h => H (hψ (h.trans (map_zero ψ).symm))
  rw [ψ.map_det] at hM
  have he : ψ.mapMatrix M = Matrix.of (fun i j => ω ^ ((R i).val * (C j).val)) := by
    ext i j
    change ψ (hz.toInteger ^ _) = _
    rw [map_pow]
    rfl
  rwa [he] at hM

end NTT
