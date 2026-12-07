import NTT.Basic

/-! # Multiplicative uncertainty
Every cyclic interval of length equal to the coefficient support contains
a nonzero evaluation. The equations for a putative empty interval form
a Vandermonde system on precisely the nonzero coefficients. -/

namespace NTT

open scoped BigOperators

variable {q : ℕ} [NeZero q] {K : Type*} [Field K] {γ : K}

private theorem eval_shift (hγ : IsPrimitiveRoot γ q) (c : Fin q → K)
    (t : Fin q) (i : ℕ) :
    evalVec γ c (t + Fin.ofNat q i) =
      ∑ a : Fin q, (c a * γ ^ (t.val * a.val)) * (γ ^ a.val) ^ i := by
  apply Finset.sum_congr rfl
  intro a _
  have h : (t + Fin.ofNat q i).val ≡ t.val + i [MOD q] := by
    change (t.val + i % q) % q % q = (t.val + i) % q
    simp [Nat.add_mod]
  rw [← pow_mul, Nat.mul_comm a.val i, mul_assoc, ← pow_add, ← Nat.add_mul]
  rw [pow_eq_pow_of_modEq (h.mul_right a.val) hγ.pow_eq_one]

private theorem exists_nonzero_in_interval (hγ : IsPrimitiveRoot γ q)
    {c : Fin q → K} (hc : c ≠ 0) (t : Fin q) :
    ∃ i : Fin (support c).card, evalVec γ c (t + Fin.ofNat q i.val) ≠ 0 := by
  classical
  by_contra! h
  let S := support c
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let x (j : Fin S.card) : K := γ ^ (e j).val.val
  let w (j : Fin S.card) : K := c (e j) * γ ^ (t.val * (e j).val.val)
  have hx : Function.Injective x := fun _ _ he =>
    e.injective (Subtype.ext (primitivePowers_injective hγ he))
  have hw : w = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
    intro i
    let f (a : Fin q) := c a * γ ^ (t.val * a.val) * (γ ^ a.val) ^ i.val
    calc
      ∑ j : Fin S.card, w j * x j ^ i.val = ∑ j : S, f j := e.sum_comp (fun j => f j)
      _ = ∑ a ∈ S, f a := Finset.sum_coe_sort _ _
      _ = ∑ a : Fin q, f a := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        have hca : c a = 0 := by simpa [S] using ha
        simp [f, hca]
      _ = evalVec γ c (t + Fin.ofNat q i.val) := (eval_shift hγ c t i.val).symm
      _ = 0 := h i
  apply hc
  funext a
  by_contra ha
  have haS : a ∈ S := (mem_support c a).2 ha
  let j := e.symm ⟨a, haS⟩
  have hn := congrFun hw j
  have he : e j = ⟨a, haS⟩ := e.apply_symm_apply _
  exact ha (by simpa [w, he, hγ.ne_zero (NeZero.ne q)] using hn)

/-- Donoho–Stark for evaluation at a primitive root, over any field. -/
theorem multiplicative_evaluation (hγ : IsPrimitiveRoot γ q) {c : Fin q → K} (hc : c ≠ 0) :
    q ≤ (support (evalVec γ c)).card * (support c).card := by
  classical
  let f : (support (evalVec γ c)) × Fin (support c).card → Fin q :=
    fun z => z.1.val - Fin.ofNat q z.2.val
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨i, hi⟩ := exists_nonzero_in_interval hγ hc t
    exact ⟨(⟨t + Fin.ofNat q i.val, (mem_support _ _).2 hi⟩, i), add_sub_cancel_right _ _⟩
  simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_le_of_surjective f hf

/-- The multiplicative uncertainty theorem of the paper, in its inverse-NTT convention. -/
theorem multiplicative_uncertainty (hγ : IsPrimitiveRoot γ q) {v : Fin q → K} (hv : v ≠ 0) :
    q ≤ (support v).card * (support (ntt hγ v)).card := by
  have hc : ntt hγ v ≠ 0 := fun h => hv ((ntt hγ).map_eq_zero_iff.mp h)
  simpa using multiplicative_evaluation hγ hc

end NTT
