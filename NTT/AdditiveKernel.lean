import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! Division of a Fourier kernel vector by its common uniformizer, and
reduction of its distinct roots to a multiple root in the residue field. -/

namespace NTT

open Polynomial Matrix
open scoped BigOperators

private theorem primitive_kernel {A I : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]
    [Fintype I] [DecidableEq I] {M : Matrix I I A} {π : A} (hπ : Prime π) (hM : M.det = 0) :
    ∃ c : I → A, M *ᵥ c = 0 ∧ ∃ i, ¬ π ∣ c i := by
  classical
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
  let S : Set A := {x | ∃ w : I → A, M *ᵥ w = 0 ∧ w i = x ∧ x ≠ 0}
  obtain ⟨x, ⟨w, hw, hwi, hx⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min S ⟨v i, v, hMv, rfl, hi⟩
  refine ⟨w, hw, ?_⟩
  by_contra! h
  choose u hu using h
  have hw' : w = π • u := by funext j; exact hu j
  have hu' : M *ᵥ u = 0 := by
    funext j
    rw [hw', Matrix.mulVec_smul] at hw
    exact (mul_eq_zero.mp (congrFun hw j)).resolve_left hπ.ne_zero
  have hui : u i ≠ 0 := by
    intro hz
    exact hx <| by rw [← hwi, hu, hz, mul_zero]
  exact hmin (u i) ⟨u, hu', rfl, hui⟩ ⟨hui, π, hπ.not_unit, by rw [← hwi, hu, mul_comm]⟩

private noncomputable def sparse {A : Type*} [CommRing A] {q k : ℕ}
    (C : Fin k ↪ Fin q) (c : Fin k → A) : A[X] :=
  ∑ j, monomial (C j).val (c j)

private theorem sparse_coeff {A : Type*} [CommRing A] {q k : ℕ}
    (C : Fin k ↪ Fin q) (c : Fin k → A) (j : Fin k) :
    (sparse C c).coeff (C j).val = c j := by
  classical
  simp [sparse, finsetSum_coeff, coeff_monomial, Fin.val_inj, C.injective.eq_iff]

private theorem sparse_support {A : Type*} [CommRing A] {q k : ℕ}
    (C : Fin k ↪ Fin q) (c : Fin k → A) :
    (sparse C c).support ⊆ Finset.univ.image (fun i => (C i).val) := by
  classical
  intro i hi
  by_contra h
  have hn : ∀ j, (C j).val ≠ i := by simpa using h
  exact (mem_support_iff.mp hi) (by simp [sparse, finsetSum_coeff, coeff_monomial, hn])

private theorem map_sparse {A B : Type*} [CommRing A] [CommRing B]
    {q k : ℕ} (C : Fin k ↪ Fin q) (c : Fin k → A) (φ : A →+* B) :
    (sparse C c).map φ = sparse C (φ ∘ c) := by
  simp [sparse, Polynomial.map_sum]

/-- The nonvanishing-minors step of Frenkel's proof, abstracted over the
cyclotomic integers and the map to their residue domain. -/
theorem fourier_minor_of_sparse_multiplicity {A B : Type*}
    [CommRing A] [IsDomain A] [WfDvdMonoid A] [CommRing B] [IsDomain B]
    {q k : ℕ} (R C : Fin k ↪ Fin q) (ζ : A) (hζ : IsPrimitiveRoot ζ q)
    (hπ : Prime (ζ - 1)) (φ : A →+* B) (hker : ∀ a, φ a = 0 ↔ (ζ - 1) ∣ a)
    (hmult : ∀ (D : B[X]), D ≠ 0 → D.natDegree < q → (X - 1)^k ∣ D → k < D.support.card) :
    (Matrix.of fun i j => ζ ^ ((R i).val * (C j).val)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hMc, j, hj⟩ := primitive_kernel hπ hdet
  let P := sparse C c
  let D := P.map φ
  have hD : D ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : B[X] => f.coeff (C j).val) hz
    apply hj
    exact (hker _).mp (by simpa [D, P, coeff_map, sparse_coeff] using hh)
  have hP : P ≠ 0 := fun h => hD <| by simp [D, h]
  have hS : D.support ⊆ Finset.univ.image (fun i => (C i).val) := by
    simpa [D, P, map_sparse] using sparse_support C (φ ∘ c)
  have hg : D.natDegree < q := by
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp (hS (natDegree_mem_support_of_nonzero hD))
    exact he ▸ (C i).isLt
  have hcard : D.support.card ≤ k := by
    apply (Finset.card_le_card hS).trans
    simpa using (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin k => (C i).val))
  let a : Fin k ↪ A := ⟨fun i => ζ ^ (R i).val, fun i j hij =>
    R.injective <| Fin.ext <| hζ.pow_inj (R i).isLt (R j).isLt hij⟩
  let T := Finset.univ.map a
  have hT : T.val ≤ P.roots := by
    apply (Multiset.le_iff_subset T.nodup).mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show x ∈ T from hx)
    apply (mem_roots hP).mpr
    change P.eval (ζ ^ (R i).val) = 0
    simpa [P, sparse, eval_finsetSum, eval_monomial, ← pow_mul, Matrix.mulVec,
      dotProduct, mul_comm] using congrFun hMc i
  have hv := (Multiset.prod_X_sub_C_dvd_iff_le_roots hP T.val).mpr hT
  have hζ' : φ ζ = 1 := by
    have : φ (ζ - 1) = 0 := (hker _).mpr dvd_rfl
    exact sub_eq_zero.mp (by simpa using this)
  have hφa (x) (hx : x ∈ T) : φ x = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    change φ (ζ ^ (R i).val) = 1
    simp [hζ']
  have hv' : (X - 1)^k ∣ D := by
    change (∏ x ∈ T, (X - Polynomial.C x : A[X])) ∣ P at hv
    have := Polynomial.map_dvd φ hv
    change _ ∣ P.map φ
    convert this using 1
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [Finset.prod_congr rfl (fun x hx => by rw [hφa x hx])]
    simp [T]
  exact (Nat.not_lt_of_ge hcard) (hmult D hD hg hv')

end NTT
