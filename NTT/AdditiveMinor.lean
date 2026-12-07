import Mathlib

/-! The integral polynomial underlying an arbitrary square Fourier minor. -/

namespace NTT

open Polynomial Filter
open scoped BigOperators

/-- At a q-th root of unity the integer products in the exponents may also
be reduced modulo q. -/
noncomputable def minorPolynomial {q k : ℕ} (R C : Fin k ↪ Fin q) : ℤ[X] :=
  (Matrix.of fun i j => (X : ℤ[X]) ^ ((R i).val * (C j).val)).det

theorem aeval_minorPolynomial {K : Type*} [CommRing K] {q k : ℕ}
    (R C : Fin k ↪ Fin q) (γ : K) :
    aeval γ (minorPolynomial R C) =
      (Matrix.of fun i j => γ ^ ((R i).val * (C j).val)).det := by
  rw [minorPolynomial, AlgHom.map_det]
  congr 1
  ext i j
  simp

/-- The nonvanishing-minors theorem of Chebotarëv for a specified length. -/
def ComplexFourierMinors (q : ℕ) : Prop :=
  ∀ (k : ℕ) (R C : Fin k ↪ Fin q) (ω : ℂ), IsPrimitiveRoot ω q →
    (Matrix.of fun i j => ω ^ ((R i).val * (C j).val)).det ≠ 0

/-- Simultaneous nonvanishing of every square minor. -/
def FourierMinors {K : Type*} [CommRing K] (q : ℕ) (γ : K) : Prop :=
  ∀ (k : ℕ) (R C : Fin k ↪ Fin q),
    (Matrix.of fun i j => γ ^ ((R i).val * (C j).val)).det ≠ 0

/-- The cyclotomic resultant of a minor is nonzero whenever the minor is
nonzero at all primitive complex roots. -/
theorem minor_resultant_ne_zero {q k : ℕ} (hq : 0 < q)
    (R C : Fin k ↪ Fin q) (h : ComplexFourierMinors q) :
    (cyclotomic q ℤ).resultant (minorPolynomial R C) ≠ 0 := by
  let D := minorPolynomial R C
  let f := cyclotomic q ℤ
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hn : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) f
  have he : φ (f.resultant D) =
      (f.map φ).leadingCoeff ^ D.natDegree * ((f.map φ).roots.map (D.map φ).eval).prod := by
    rw [← resultant_map_map, ← hn]
    exact resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _)
  have hc : f.map φ = cyclotomic q ℂ := map_cyclotomic _ _
  have hD : 0 ∉ ((f.map φ).roots.map (D.map φ).eval) := by
    intro hz
    obtain ⟨ω, hω, hz⟩ := Multiset.mem_map.mp hz
    rw [hc, mem_roots (cyclotomic_ne_zero q ℂ)] at hω
    letI : NeZero q := ⟨hq.ne'⟩
    have hω' : IsPrimitiveRoot ω q := isRoot_cyclotomic_iff.mp hω
    apply h k R C ω hω'
    rw [← aeval_minorPolynomial]
    simpa [D, φ, aeval_def, eval₂_eq_eval_map] using hz
  intro hz
  change f.resultant D = 0 at hz
  rw [hz, map_zero, hc, (cyclotomic.monic q ℂ).leadingCoeff, one_pow, one_mul] at he
  apply hD
  rw [hc]
  exact Multiset.prod_eq_zero_iff.mp he.symm

/-- In every residue characteristic outside the prime divisors of the
integral resultant, the minor is nonsingular at all primitive roots. -/
theorem minor_ne_zero_mod {q k p : ℕ} [Fact p.Prime] (hq : 0 < q)
    (R C : Fin k ↪ Fin q) (γ : ZMod p) (hγ : IsPrimitiveRoot γ q)
    (hp : ((cyclotomic q ℤ).resultant (minorPolynomial R C) : ZMod p) ≠ 0) :
    (Matrix.of fun i j => γ ^ ((R i).val * (C j).val)).det ≠ 0 := by
  intro hz
  have hfc : (cyclotomic q ℤ).natDegree ≠ 0 := by
    rw [natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr hq).ne'
  obtain ⟨a, b, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant
    (cyclotomic q ℤ) (minorPolynomial R C) le_rfl le_rfl (Or.inl hfc)
  have hroot : aeval γ (cyclotomic q ℤ) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hγ.isRoot_cyclotomic hq
  have hrootD : aeval γ (minorPolynomial R C) = 0 := (aeval_minorPolynomial R C γ).trans hz
  apply hp
  simpa [hroot, hrootD] using (congrArg (aeval γ) he).symm

/-- The finite-field transfer of Chebotarëv, uniformly over ranks, rows,
columns and choices of the primitive root. -/
theorem eventually_fourierMinors {q : ℕ} (hq : 0 < q) (h : ComplexFourierMinors q) :
    ∀ᶠ p : ℕ in atTop, ∀ (_hp : Fact p.Prime) (γ : ZMod p),
      IsPrimitiveRoot γ q → FourierMinors q γ := by
  classical
  have H : ∀ᶠ p : ℕ in atTop, ∀ (k : Fin (q + 1)) (R C : Fin k.val ↪ Fin q),
      ¬ (p : ℤ) ∣ (cyclotomic q ℤ).resultant (minorPolynomial R C) := by
    simp only [Filter.eventually_all]
    intro k R C
    let d := (cyclotomic q ℤ).resultant (minorPolynomial R C)
    have hd : d ≠ 0 := minor_resultant_ne_zero hq R C h
    filter_upwards [eventually_gt_atTop d.natAbs] with p hp
    intro hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.natAbs_dvd_natAbs.mpr hdvd)
    simp at hle
    omega
  filter_upwards [H] with p hp
  intro hpp γ hγ k R C
  letI : Fact p.Prime := hpp
  have hk : k ≤ q := by simpa using Fintype.card_le_of_injective R R.injective
  apply minor_ne_zero_mod hq R C γ hγ
  exact fun e => hp ⟨k, by omega⟩ R C ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)

end NTT
