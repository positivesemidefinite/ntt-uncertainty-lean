import NTT.WeakDescartes
import NTT.PITSparse

namespace NTT
open Finset Polynomial
open scoped BigOperators

/-- Count subgroup roots of the polynomial specified by its exponents and coefficients. -/
noncomputable def sparseRootCount {k q p : ℕ} [Fact p.Prime] (α : Fin k → Fin q)
    (β : Fin k → ZMod p) :=
  ((nthRootsFinset q (1 : ZMod p)).filter fun z => ∑ j, β j * z ^ (α j).val = 0).card

theorem sparseRootCount_eq {k q p : ℕ} [Fact p.Prime] {α : Fin k → Fin q}
    (hα : Function.Injective α) (c : Fin k → ℤ) :
    sparseRootCount α (fun j => (c j : ZMod p)) = subgroupRootCount p q (PIT.place α c) := by
  classical
  unfold sparseRootCount subgroupRootCount
  congr 1
  apply Finset.filter_congr
  intro z _
  rw [← Polynomial.eval_map, eval_coeffPolynomial]
  rw [PIT.place_sum hα c (fun i a => (a : ZMod p) * z ^ i.val) (by simp)]

theorem place_has_zero {k q : ℕ} (hkq : k < q) (α : Fin k → Fin q) (c : Fin k → ℤ) :
    ∃ i, PIT.place α c i = 0 := by
  classical
  have H := (Finset.card_le_card (PIT.place_support_subset α c)).trans card_image_le
  by_contra! h
  have hs : support (PIT.place α c) = univ := eq_univ_of_forall (fun i => (mem_support ..).mpr (h i))
  simp [hs] at H
  omega

theorem place_abs_le {k q : ℕ} (α : Fin k → Fin q) (hα : Function.Injective α)
    (c : Fin k → ℤ) (w : ℝ) (hw : 0 ≤ w) (hc : ∀ j, |(c j : ℝ)| ≤ w) :
    ∀ i, |(PIT.place α c i : ℝ)| ≤ w := by
  classical
  intro i
  by_cases h : i ∈ univ.image α
  · obtain ⟨j, _, rfl⟩ := mem_image.mp h
    simpa [PIT.place_image hα] using hc j
  · have hs : i ∉ support (PIT.place α c) := fun hi => h ((PIT.place_support_subset α c) hi)
    have hz : PIT.place α c i = 0 := by simpa using hs
    simpa [hz] using hw

/-- Appendix B, first estimate in the paper's sparse-exponent notation. -/
theorem weakDescartes_sparse {p q k : ℕ} [Fact q.Prime] [Fact p.Prime]
    (hpq : q ∣ p - 1) (hk : 0 < k) (hkq : k < q) (α : Fin k → Fin q)
    (hα : Function.Injective α) (β : Fin k → ZMod p) (hβ : ∀ j, β j ≠ 0)
    (c : Fin k → ℤ) (hc : ∀ j, (c j : ZMod p) = β j) :
    (sparseRootCount α β : ℝ) ≤ 1 + (q - 1 : ℝ) / (2 * Real.log p) *
      Real.log ((q : ℝ) / (q - 1) * ∑ j, (c j : ℝ) ^ 2) := by
  have hn : c ⟨0,hk⟩ ≠ 0 := fun h => hβ ⟨0,hk⟩ (by rw [← hc, h, Int.cast_zero])
  rw [← funext hc, sparseRootCount_eq hα]
  have H := weakDescartes hpq (PIT.place α c) (PIT.place_ne_zero hα hn) (place_has_zero hkq α c)
  simpa only [PIT.place_sum hα c (fun _ a => (a : ℝ)^2) (by simp)] using H

/-- Appendix B, the half-subgroup conclusion with arbitrary valid lifts. -/
theorem weakDescartes_sparse_half {p q k : ℕ} [Fact q.Prime] [Fact p.Prime]
    (hodd : Odd q) (hpq : q ∣ p - 1) (hk : 0 < k) (hkq : k < q) (α : Fin k → Fin q)
    (hα : Function.Injective α) (β : Fin k → ZMod p) (hβ : ∀ j, β j ≠ 0)
    (c : Fin k → ℤ) (hc : ∀ j, (c j : ZMod p) = β j) (w : ℝ)
    (hw : ∀ j, |(c j : ℝ)| ≤ w) (hsmall : (q : ℝ) * k * w^2 < (q-1) * p) :
    sparseRootCount α β ≤ (q - 1) / 2 := by
  have hn : c ⟨0,hk⟩ ≠ 0 := fun h => hβ ⟨0,hk⟩ (by rw [← hc, h, Int.cast_zero])
  rw [← funext hc, sparseRootCount_eq hα]
  apply weakDescartes_half hodd hpq _ (PIT.place_ne_zero hα hn) (place_has_zero hkq α c)
    _ w (place_abs_le α hα c w ((abs_nonneg _).trans (hw ⟨0,hk⟩)) hw) hsmall
  simpa using (Finset.card_le_card (PIT.place_support_subset α c)).trans card_image_le

end NTT
