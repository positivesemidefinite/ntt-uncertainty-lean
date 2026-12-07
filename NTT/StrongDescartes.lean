import NTT.Additive
import NTT.PITSubgroup

/-! The nonuniform strong Descartes rule, counting field elements in the subgroup. -/
namespace NTT

open Filter Polynomial Finset

theorem nonuniform_strong_descartes_subgroup {q : ℕ} (hq : q.Prime) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], q ∣ p - 1 →
      ∀ (k : ℕ), 0 < k → ∀ (α : Fin k ↪ Fin q) (β : Fin k → ZMod p), (∀ j, β j ≠ 0) →
        ((nthRootsFinset q (1 : ZMod p)).filter
          (fun a => (∑ j, β j * a ^ (α j).val) = 0)).card ≤ k - 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  filter_upwards [nonuniform_strong_descartes hq] with p hp
  intro hpp hpq k hk α β hβ
  obtain ⟨γ,hroot⟩ := PIT.exists_generator hpq
  rw [PIT.nthRoots_eq_image hroot, filter_image, card_image_of_injective _
    (primitivePowers_injective hroot)]
  exact hp _ hroot k hk α β hβ

end NTT
