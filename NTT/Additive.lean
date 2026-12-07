import NTT.Basic
import NTT.Chebotarev

namespace NTT

open Filter Matrix
open scoped BigOperators

/-- A nonzero vector cannot vanish at as many Fourier coordinates as it
has nonzero coefficients when all square minors are nonsingular. -/
theorem zeros_lt_support_of_fourierMinors {K : Type*} [Field K] {q : ℕ}
    (γ : K) (h : FourierMinors q γ) (c : Fin q → K) (hc : c ≠ 0) :
    (support (evalVec γ c))ᶜ.card < (support c).card := by
  classical
  by_contra! hle
  let S := support c
  let Z := (support (evalVec γ c))ᶜ
  let C := (S.orderEmbOfFin rfl).toEmbedding
  let R := (Z.orderEmbOfCardLe hle).toEmbedding
  let M := Matrix.of fun i j => γ ^ ((R i).val * (C j).val)
  have hc' : (fun j => c (C j)) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by simpa [funext_iff] using hc
    have him : i ∈ S := (mem_support c i).mpr hi
    rw [← S.map_orderEmbOfFin_univ rfl] at him
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp him
    exact fun h0 => hi (congrFun h0 j)
  apply hc'
  apply Matrix.eq_zero_of_mulVec_eq_zero (M := M) (h _ R C)
  funext i
  have hz : evalVec γ c (R i) = 0 := by
    have hm := Z.orderEmbOfCardLe_mem hle i
    simpa [Z, R] using hm
  change (∑ j, γ ^ ((R i).val * (C j).val) * c (C j)) = 0
  calc
    _ = ∑ j ∈ S, γ ^ ((R i).val * j.val) * c j := by
      conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl, Finset.sum_map]
    _ = ∑ j : Fin q, γ ^ ((R i).val * j.val) * c j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have : c j = 0 := by simpa [S] using hj
      simp [this]
    _ = 0 := by simpa [evalVec, mul_comm] using hz

theorem additive_of_fourierMinors {K : Type*} [Field K] {q : ℕ}
    (γ : K) (hγ : IsPrimitiveRoot γ q) (h : FourierMinors q γ)
    (v : Fin q → K) (hv : v ≠ 0) :
    q + 1 ≤ (support v).card + (support (ntt hγ v)).card := by
  have hw : ntt hγ v ≠ 0 := fun h0 => hv ((ntt hγ).map_eq_zero_iff.mp h0)
  have hz := zeros_lt_support_of_fourierMinors γ h (ntt hγ v) hw
  rw [evalVec_ntt, Finset.card_compl, Fintype.card_fin] at hz
  omega

/-- Hyperinvertibility and additive uncertainty are equivalent for the Fourier matrix. -/
theorem fourierMinors_iff_additive {K : Type*} [Field K] {q : ℕ}
    (γ : K) (hγ : IsPrimitiveRoot γ q) :
    FourierMinors q γ ↔ ∀ (v : Fin q → K), v ≠ 0 →
      q + 1 ≤ (support v).card + (support (ntt hγ v)).card := by
  classical
  refine ⟨additive_of_fourierMinors γ hγ, ?_⟩
  intro h k R C hdet
  let M := Matrix.of fun i j => γ ^ ((R i).val * (C j).val)
  obtain ⟨b, hb, hMb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show M.det = 0 from hdet)
  let a := Function.extend C b (0 : Fin q → K)
  have ha (j : Fin k) : a (C j) = b j := C.injective.extend_apply _ _ _
  have hout (i : Fin q) (hi : i ∉ Finset.univ.map C) : a i = 0 :=
    Function.extend_apply' _ _ _ (by simpa using hi)
  have han : a ≠ 0 := by
    intro h0
    exact hb <| funext fun j => (ha j).symm.trans (congrFun h0 (C j))
  have hs : (support a).card ≤ k := by
    have H : support a ⊆ Finset.univ.map C := by
      intro i hi
      by_contra hn
      exact (mem_support a i).mp hi (hout i hn)
    simpa using Finset.card_le_card H
  let v := evalVec γ a
  have hv : v ≠ 0 := by
    intro hz
    apply han
    simpa [v] using congrArg (ntt hγ) hz
  have he (i : Fin k) : v (R i) = 0 := by
    change (∑ j, a j * γ ^ ((R i).val * j.val)) = 0
    calc
      _ = ∑ j ∈ Finset.univ.map C, a j * γ ^ ((R i).val * j.val) :=
        (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [hout j hj, zero_mul])).symm
      _ = 0 := by simpa [M, Matrix.mulVec, dotProduct, ha, mul_comm] using congrFun hMb i
  have hzeros : Finset.univ.map R ⊆ (support v)ᶜ := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    simpa using he i
  have hk : k ≤ q - (support v).card := by simpa [Finset.card_compl] using Finset.card_le_card hzeros
  have hvCard := Finset.card_le_univ (support v)
  simp only [Fintype.card_fin] at hvCard
  have hbound := h v hv
  rw [show ntt hγ v = a from ntt_evalVec hγ a] at hbound
  omega

/-- A sparse sum with nonzero coefficients and distinct exponents has
fewer than k subgroup roots, parametrized by the powers of γ. -/
theorem descartes_of_fourierMinors {K : Type*} [Field K] [DecidableEq K] {q k : ℕ}
    (γ : K) (h : FourierMinors q γ) (hk : 0 < k)
    (α : Fin k ↪ Fin q) (β : Fin k → K) (hβ : ∀ i, β i ≠ 0) :
    (Finset.univ.filter (fun t : Fin q =>
      (∑ j : Fin k, β j * (γ ^ t.val) ^ (α j).val) = 0)).card ≤ k - 1 := by
  classical
  let Z := Finset.univ.filter (fun t : Fin q =>
    (∑ j : Fin k, β j * (γ ^ t.val) ^ (α j).val) = 0)
  change Z.card ≤ k - 1
  by_contra! hn
  have hle : k ≤ Z.card := by omega
  let R := (Z.orderEmbOfCardLe hle).toEmbedding
  let M := Matrix.of fun i j => γ ^ ((R i).val * (α j).val)
  have hz : M *ᵥ β = 0 := by
    funext i
    have hi := Z.orderEmbOfCardLe_mem hle i
    have hi' : R i ∈ Z := hi
    simpa [Z, M, Matrix.mulVec, dotProduct, pow_mul, mul_comm (β _)] using hi'
  exact hβ ⟨0,hk⟩ (congrFun (Matrix.eq_zero_of_mulVec_eq_zero (M := M) (h _ R α) hz) _)

/-- Finite-field hyperinvertibility for each fixed prime Fourier length.
The threshold in p is uniform in the primitive root. -/
theorem finite_field_hyperinvertibility {q : ℕ} (hq : q.Prime) :
    ∀ᶠ p : ℕ in atTop, ∀ (_hp : Fact p.Prime) (γ : ZMod p),
      IsPrimitiveRoot γ q → FourierMinors q γ :=
  eventually_fourierMinors hq.pos (chebotarev hq)

/-- The formal Additive Uncertainty theorem. Existence of an order-q root
already forces admissibility for a prime p. -/
theorem additive_uncertainty {q : ℕ} (hq : q.Prime) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (γ : ZMod p) (hγ : IsPrimitiveRoot γ q)
      (v : Fin q → ZMod p), v ≠ 0 →
      q + 1 ≤ (support v).card + (support (ntt hγ v)).card := by
  filter_upwards [finite_field_hyperinvertibility hq] with p hp
  intro hpp γ hγ v hv
  exact additive_of_fourierMinors γ hγ (hp hpp γ hγ) v hv

/-- The nonuniform strong Descartes rule. Distinct indices t give distinct
subgroup elements γ^t because γ is a primitive root. -/
theorem nonuniform_strong_descartes {q : ℕ} (hq : q.Prime) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (γ : ZMod p), IsPrimitiveRoot γ q →
      ∀ (k : ℕ), 0 < k → ∀ (α : Fin k ↪ Fin q) (β : Fin k → ZMod p), (∀ j, β j ≠ 0) →
      (Finset.univ.filter (fun t : Fin q =>
        (∑ j : Fin k, β j * (γ ^ t.val) ^ (α j).val) = 0)).card ≤ k - 1 := by
  filter_upwards [finite_field_hyperinvertibility hq] with p hp
  intro hpp γ hγ k hk α β hβ
  exact descartes_of_fourierMinors γ (hp hpp γ hγ) hk α β hβ

end NTT
