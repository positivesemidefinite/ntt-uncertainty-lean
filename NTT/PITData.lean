import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The finite-field one-query test in Section 4 of the manuscript. -/

namespace NTT.PIT
open MvPolynomial
open scoped BigOperators

structure Input (n k : ℕ) where
  f : Fin k → MvPolynomial (Fin n) ℤ
  g : Fin k → MvPolynomial (Fin n) ℤ
  h : Fin k → MvPolynomial (Fin n) ℤ

namespace Input
variable {n k : ℕ} (P : Input n k)

noncomputable def cross (i j : Fin k) := P.g i * P.h j - P.g j * P.h i

def Condensed : Prop := (∀ j, P.h j ≠ 0) ∧ ∀ i j, i ≠ j → P.cross i j ≠ 0

def DegreeLE (d : ℕ) : Prop :=
  ∀ j, (P.f j).totalDegree ≤ d ∧ (P.g j).totalDegree ≤ d ∧ (P.h j).totalDegree ≤ d

def small (w : ℕ) (Q : MvPolynomial (Fin n) ℤ) := ∀ m, (Q.coeff m).natAbs ≤ w

def HeightLE (w : ℕ) : Prop :=
  (∀ i, small w (P.f i) ∧ small w (P.h i)) ∧ ∀ i j, i ≠ j → small w (P.cross i j)

noncomputable def realVal (x : Fin n → ℝ) (Q : MvPolynomial (Fin n) ℤ) : ℝ :=
  eval₂ (Int.castRingHom ℝ) x Q

def RealZero : Prop := ∀ x : Fin n → ℝ, (∀ j, realVal x (P.h j) ≠ 0) →
  ∑ j, realVal x (P.f j) * Real.exp (realVal x (P.g j) / realVal x (P.h j)) = 0

theorem realZero_of_coefficients_zero (h : ∀ j, P.f j = 0) : P.RealZero := by
  intro x _
  simp [h, realVal]

noncomputable def red (p : ℕ) (Q : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p)) Q

noncomputable def exponent {q : ℕ} [Fact q.Prime] (v : Fin n → ZMod q) (j : Fin k) : ZMod q :=
  eval v (red q (P.g j)) / eval v (red q (P.h j))

noncomputable def queryPoly {p q : ℕ} [Fact q.Prime] (v : Fin n → ZMod q)
    (γ : ZMod p) (r : Fin q) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ j, C (γ ^ (r.val * (P.exponent v j).val)) * red p (P.f j)

/-- Undefined evaluations (zero denominator) and defined zero evaluations are accepted. -/
def Accepts {p q : ℕ} [Fact q.Prime] (v : Fin n → ZMod q) (γ : ZMod p)
    (r : Fin q) (u : Fin n → ZMod p) : Prop :=
  (∃ j, eval v (red q (P.h j)) = 0) ∨ eval u (P.queryPoly v γ r) = 0

theorem accepts_of_coefficients_zero (h : ∀ j, P.f j = 0) {p q : ℕ} [Fact q.Prime]
    (v : Fin n → ZMod q) (γ : ZMod p) (r : Fin q) (u : Fin n → ZMod p) :
    P.Accepts v γ r u := by
  right
  simp [queryPoly, red, h]

theorem red_ne_zero {q w : ℕ} {Q : MvPolynomial (Fin n) ℤ}
    (hQ : Q ≠ 0) (hh : small w Q) (hw : w < q) : red q Q ≠ 0 := by
  intro hz
  apply hQ
  ext m
  have hc := congrArg (MvPolynomial.coeff m) hz
  simp only [red, coeff_map, Int.coe_castRingHom, coeff_zero] at hc
  rw [coeff_zero]
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
  simpa using (hh m).trans_lt hw

theorem red_degree_le (p : ℕ) (Q : MvPolynomial (Fin n) ℤ) :
    (red p Q).totalDegree ≤ Q.totalDegree := by
  unfold red
  exact Finset.sup_mono (support_map_subset (Int.castRingHom (ZMod p)) Q)

theorem queryPoly_degree_le {p q d : ℕ} [Fact q.Prime] (hd : P.DegreeLE d)
    (v : Fin n → ZMod q) (γ : ZMod p) (r : Fin q) : (P.queryPoly v γ r).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using (red_degree_le p (P.f i)).trans (hd i).1)

end Input
end NTT.PIT
