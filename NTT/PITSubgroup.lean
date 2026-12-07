import Mathlib.FieldTheory.Finite.Basic
import NTT.WeakDescartes

/-! Uniform sampling in the subgroup of order `q` and its frequency parametrization. -/
namespace NTT.PIT

open Polynomial Finset
open scoped BigOperators

/-- Admissibility supplies the generator used in the analysis of the experiment. -/
theorem exists_generator {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : q ∣ p - 1) :
    ∃ γ : ZMod p, IsPrimitiveRoot γ q := by
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) q (by
    rwa [ZMod.card_units])
  exact ⟨a, IsPrimitiveRoot.iff_orderOf.mpr (by rwa [orderOf_units])⟩

variable {p q : ℕ} [Fact p.Prime] [hq : Fact q.Prime] {γ : ZMod p}

private theorem pow_mem_subgroup (hγ : IsPrimitiveRoot γ q) (r : Fin q) :
    γ ^ r.val ∈ nthRootsFinset q (1 : ZMod p) := by
  apply (mem_nthRootsFinset hq.out.pos _).2
  rw [← pow_mul, Nat.mul_comm, pow_mul, hγ.pow_eq_one, one_pow]

lemma nthRoots_eq_image (hγ : IsPrimitiveRoot γ q) :
    nthRootsFinset q (1 : ZMod p) = univ.image (fun r : Fin q => γ ^ r.val) := by
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,he⟩ := hγ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hq.out.pos _).1 ha)
    exact mem_image.mpr ⟨⟨i,hi⟩, mem_univ _, he⟩
  · intro ha
    obtain ⟨r, _, rfl⟩ := mem_image.mp ha
    exact pow_mem_subgroup hγ r

theorem subgroupRootCount_eq (hγ : IsPrimitiveRoot γ q) (c : Fin q → ℤ) :
    subgroupRootCount p q c = (univ.filter (fun t : Fin q =>
      NTT.evalVec γ (fun i => (c i : ZMod p)) t = 0)).card := by
  classical
  rw [subgroupRootCount, nthRoots_eq_image hγ, filter_image,
    card_image_of_injective _ (primitivePowers_injective hγ)]
  simp only [← Polynomial.eval_map, eval_coeffPolynomial, evalVec, pow_mul]

end NTT.PIT
