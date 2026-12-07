import NTT.PITData
import NTT.RationalExp
import Mathlib.Algebra.MvPolynomial.Funext

/-! Li--Wu's real identity criterion for condensed exponential polynomials. -/

namespace NTT.PIT.Input

open MvPolynomial
open scoped BigOperators

private theorem realVal_int {n : ℕ} (x : Fin n → ℤ) (Q : MvPolynomial (Fin n) ℤ) :
    realVal (fun i => (x i : ℝ)) Q = (eval x Q : ℝ) := by
  simpa only [realVal, eval₂_id, Function.comp_def, Int.coe_castRingHom, RingHom.comp_id] using
    (eval₂_comp_left (Int.castRingHom ℝ) (RingHom.id _) x Q).symm

/-- Condensation ensures that integer specialization preserves the distinct
rational exponents and any selected nonzero coefficient at some point. -/
theorem coefficients_zero_of_realZero {n k : ℕ} (P : Input n k)
    (hc : P.Condensed) (hP : P.RealZero) : ∀ j, P.f j = 0 := by
  classical
  intro a
  by_contra ha
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun ij => ij.1 ≠ ij.2)
  let F := (P.f a) * (∏ j, P.h j) * (∏ ij ∈ pairs, P.cross ij.1 ij.2)
  have hF : F ≠ 0 := mul_ne_zero (mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr (fun i _ => hc.1 i)))
    (Finset.prod_ne_zero_iff.mpr (fun ij h => hc.2 _ _ (Finset.mem_filter.mp h).2))
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℤ, eval x F ≠ 0 := by
    by_contra! h
    exact hF (MvPolynomial.funext (by simpa using h))
  simp only [F, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  have hh (i : Fin k) := hx.1.2 i (Finset.mem_univ _)
  let r (i : Fin k) : ℚ := (eval x (P.g i) : ℚ) / eval x (P.h i)
  have hri : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hc' := hx.2 (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp only [cross, map_sub, map_mul, ne_eq, sub_eq_zero] at hc'
    apply hc'
    have hhi : (eval x (P.h i) : ℚ) ≠ 0 := by exact_mod_cast hh i
    have hhj : (eval x (P.h j) : ℚ) ≠ 0 := by exact_mod_cast hh j
    exact_mod_cast (div_eq_div_iff hhi hhj).mp hij
  have hrel := hP (fun i => (x i : ℝ)) (by
    intro i
    rw [realVal_int]
    exact_mod_cast hh i)
  simp only [realVal_int] at hrel
  have hz : ∑ i, (eval x (P.f i) : ℂ) * Complex.exp (r i : ℂ) = 0 := by
    apply_fun Complex.ofReal at hrel
    simpa [r, Complex.ofReal_exp] using hrel
  exact hx.1.1 (NTT.PIT.eq_zero_of_rational_exp_relation r hri _ hz a)

/-- Li--Wu's equivalence, with real evaluation restricted to the common domain. -/
theorem realZero_iff {n k : ℕ} (P : Input n k) (hc : P.Condensed) :
    P.RealZero ↔ ∀ j, P.f j = 0 :=
  ⟨P.coefficients_zero_of_realZero hc, P.realZero_of_coefficients_zero⟩

end NTT.PIT.Input
