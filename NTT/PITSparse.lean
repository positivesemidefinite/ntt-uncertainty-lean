import NTT.Basic
import NTT.PITSeparation

namespace NTT.PIT
open Finset MvPolynomial
open scoped BigOperators

/-- Place the integer coefficients of one monomial at the sampled exponents. -/
noncomputable def place {k q : ℕ} (a : Fin k → Fin q) (b : Fin k → ℤ) (i : Fin q) : ℤ :=
  ∑ j, if a j = i then b j else 0

lemma place_image {k q : ℕ} {a : Fin k → Fin q} (ha : Function.Injective a)
    (b : Fin k → ℤ) (j : Fin k) : place a b (a j) = b j := by
  simp [place, ha.eq_iff]

lemma place_support_subset {k q : ℕ} (a : Fin k → Fin q) (b : Fin k → ℤ) :
    NTT.support (place a b) ⊆ univ.image a := by
  classical
  intro i hi
  by_contra hn
  have hh : ∀ j, a j ≠ i := fun j e => hn (mem_image.mpr ⟨j, mem_univ _, e⟩)
  exact (NTT.mem_support ..).mp hi (by simp [place, hh])

lemma place_ne_zero {k q : ℕ} {a : Fin k → Fin q} (ha : Function.Injective a)
    {b : Fin k → ℤ} {j : Fin k} (hb : b j ≠ 0) : place a b ≠ 0 := by
  intro hz
  have h := congrFun hz (a j)
  exact hb (by simpa [place_image ha] using h)

lemma place_sum {k q : ℕ} {a : Fin k → Fin q} (ha : Function.Injective a)
    (b : Fin k → ℤ) {R : Type*} [AddCommMonoid R] (f : Fin q → ℤ → R)
    (hf : ∀ i, f i 0 = 0) :
    ∑ i, f i (place a b i) = ∑ j, f (a j) (b j) := by
  classical
  rw [← sum_subset (s₁ := univ.image a) (s₂ := univ) (subset_univ _) (by
    intro i _ hi
    have hh : ∀ j, a j ≠ i := fun j e => hi (mem_image.mpr ⟨j, mem_univ _, e⟩)
    simp [place, hh, hf])]
  rw [sum_image (fun _ _ _ _ e => ha e)]
  simp [place_image ha]

section
variable {n k q : ℕ} [Fact q.Prime] (P : Input n k)
    (v : Fin n → ZMod q)

noncomputable def exponentIndex (j : Fin k) : Fin q := ⟨(P.exponent v j).val, (P.exponent v j).val_lt⟩

theorem exponentIndex_injective (hv : MvPolynomial.eval v (P.separationPoly q) ≠ 0) :
    Function.Injective (exponentIndex P v) := by
  intro i j h
  apply P.good_exponents hv
  apply ZMod.val_injective q
  exact congrArg Fin.val h

theorem coeff_queryPoly_eq_evalVec {p : ℕ} (γ : ZMod p) (r : Fin q) (m : Fin n →₀ ℕ)
    (hv : MvPolynomial.eval v (P.separationPoly q) ≠ 0) :
    (P.queryPoly v γ r).coeff m =
      NTT.evalVec γ (fun i => (place (exponentIndex P v) (fun j => (P.f j).coeff m) i : ZMod p)) r := by
  classical
  let f (i : Fin q) (z : ℤ) : ZMod p := z * γ ^ (r.val * i.val)
  have he := place_sum (exponentIndex_injective P v hv) (fun j => (P.f j).coeff m) f
    (by intro i; simp [f])
  unfold NTT.evalVec
  rw [show (∑ i, (place (exponentIndex P v) (fun j => (P.f j).coeff m) i : ZMod p)
    * γ ^ (r.val*i.val)) = _ from he]
  simp only [Input.queryPoly, Input.red, coeff_sum, coeff_C_mul, coeff_map, f, exponentIndex,
    Int.coe_castRingHom]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

end
end NTT.PIT
