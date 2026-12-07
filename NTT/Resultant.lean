import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! Divisibility of cyclotomic resultants by a prime power, by lifting the
distinct primitive roots to the p-adic integers and applying multiplicativity. -/
namespace NTT

open Polynomial
open scoped Polynomial

private theorem residue_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem lift_primitive {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hpq : q ∣ p - 1) {a : ZMod p} (ha : IsPrimitiveRoot a q) :
    ∃ z : ℤ_[p], IsPrimitiveRoot z q ∧ PadicInt.toZMod z = a := by
  classical
  let f : (ℤ_[p])[X] := X ^ q - 1
  let x : ℤ_[p] := a.val
  have hx : PadicInt.toZMod x = a := by simp [x]
  have hqp : q < p := by
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) hpq).trans_lt
      (Nat.sub_lt hp.out.pos Nat.one_pos)
  have hq0 : (q : ZMod p) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt hq.out.pos hqp) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have ha0 : a ≠ 0 := ha.ne_zero hq.out.pos.ne'
  have hf : PadicInt.toZMod (f.aeval x) = 0 := by
    simp [f, hx, ha.pow_eq_one]
  have hd : PadicInt.toZMod (f.derivative.aeval x) ≠ 0 := by
    simp [f, derivative_X_pow, hx, hq0, ha0]
  have hn : ‖f.derivative.aeval x‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    exact le_of_not_gt fun h => hd ((residue_eq_zero_iff _).mpr
      ((PadicInt.norm_lt_one_iff_dvd _).mp h))
  have hs : ‖f.aeval x‖ < ‖f.derivative.aeval x‖ ^ 2 := by
    rw [hn, one_pow, PadicInt.norm_lt_one_iff_dvd]
    exact (residue_eq_zero_iff _).mp hf
  obtain ⟨z, hz, hz', _, _⟩ := hensels_lemma hs
  rw [hn, PadicInt.norm_lt_one_iff_dvd, ← residue_eq_zero_iff, map_sub, hx,
    sub_eq_zero] at hz'
  refine ⟨z, isPrimitiveRoot_of_mem_nthRootsFinset hq.out ?_ ?_, hz'⟩
  · apply (mem_nthRootsFinset hq.out.pos 1).2
    simpa [f, sub_eq_zero] using hz
  · intro h
    exact ha.ne_one hq.out.one_lt (by simpa [h] using hz'.symm)

private theorem pow_dvd_resultant_of_roots {R : Type*} [CommRing R] [IsDomain R]
    (f g : R[X]) (hf : f ≠ 0) (n : ℕ) (hg : g.natDegree ≤ n)
    (s : Finset R) (u : R) (hs : ∀ a ∈ s, f.IsRoot a ∧ u ∣ g.eval a) :
    u ^ s.card ∣ f.resultant g f.natDegree n := by
  classical
  let h : R[X] := ∏ a ∈ s, (X - C a)
  have hh : h.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hdiv : h ∣ f := by
    change (s.1.map (fun a => X - C a)).prod ∣ f
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hf _).2
    apply (Multiset.le_iff_subset s.nodup).2
    intro a ha
    exact (mem_roots hf).2 (hs a ha).1
  obtain ⟨b, hb⟩ := hdiv
  have hb0 : b ≠ 0 := fun h0 => hf (by simp [hb, h0])
  rw [hb, natDegree_mul hh.ne_zero hb0, resultant_mul_left _ _ _ _ hg]
  apply dvd_mul_of_dvd_left
  dsimp only [h]
  rw [resultant_prod_left _ _ _ _ (by simp) hg]
  simp_rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg]
  simpa using Finset.prod_dvd_prod_of_dvd (s := s) (f := fun _ => u)
    (g := fun a => g.eval a) (fun a ha => (hs a ha).2)

/-- The prime power in the manuscript's divisibility lemma. The order of the
arguments of the resultant is chosen so that the Poisson formula has positive sign. -/
theorem pow_card_dvd_resultant (q p : ℕ) [hq : Fact q.Prime] [Fact p.Prime]
    (hpq : q ∣ p - 1) (F : ℤ[X]) :
    (p : ℤ) ^ ((primitiveRoots q (ZMod p)).filter
      (fun a => F.eval₂ (Int.castRingHom _) a = 0)).card ∣
      (cyclotomic q ℤ).resultant F (Nat.totient q) F.natDegree := by
  classical
  let s := (primitiveRoots q (ZMod p)).filter (fun a => F.eval₂ (Int.castRingHom _) a = 0)
  have hl (a : s) := lift_primitive hpq ((mem_primitiveRoots hq.out.pos).1
    (Finset.mem_filter.mp a.property).1)
  choose z hz hr using hl
  have inj : Function.Injective z := fun a b hab => Subtype.ext <|
    (hr a).symm.trans <| (congrArg PadicInt.toZMod hab).trans (hr b)
  let t := Finset.univ.image z
  have hcard : t.card = s.card := by simp [t, Finset.card_image_of_injective _ inj]
  let φ : ℤ →+* ℤ_[p] := Int.castRingHom _
  have h := pow_dvd_resultant_of_roots (cyclotomic q ℤ_[p]) (F.map φ)
    (cyclotomic_ne_zero _ _) F.natDegree natDegree_map_le t (p : ℤ_[p]) (by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      refine ⟨(hz a).isRoot_cyclotomic hq.out.pos, (residue_eq_zero_iff _).mp ?_⟩
      rw [eval_map, hom_eval₂, hr]
      rw [Subsingleton.elim (PadicInt.toZMod.comp φ) (Int.castRingHom _)]
      exact (Finset.mem_filter.mp a.property).2)
  rw [natDegree_cyclotomic, ← map_cyclotomic q φ, resultant_map_map, hcard] at h
  exact (PadicInt.pow_p_dvd_int_iff _ _).mp h

end NTT
