import NTT.PITData

namespace NTT.PIT
open MvPolynomial Finset
open scoped BigOperators

/-- Uniform expectation, used only with nonempty sample spaces in the test. -/
noncomputable def avg {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

noncomputable def ind (E : Prop) : ℝ := by classical exact if E then 1 else 0

lemma ind_of_true {E : Prop} (h : E) : ind E = 1 := by simp [ind, h]
lemma ind_of_false {E : Prop} (h : ¬ E) : ind E = 0 := by simp [ind, h]

lemma avg_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  unfold avg
  gcongr with i
  exact h i

lemma avg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  simp [avg, mul_div_cancel_left₀, Fintype.card_ne_zero]

lemma avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]

lemma avg_ind {A : Type*} [Fintype A] (E : A → Prop) [DecidablePred E] :
    avg (fun a => ind (E a)) = ((univ.filter E).card : ℝ) / Fintype.card A := by
  unfold avg
  have he (a : A) : ind (E a) = if E a then (1:ℝ) else 0 := by
    by_cases h : E a <;> simp [ind, h]
  simp_rw [he]
  rw [sum_boole (R := ℝ) E univ]

lemma eval_zero_bound {n p d : ℕ} [Fact p.Prime] {Q : MvPolynomial (Fin n) (ZMod p)}
    (hne : Q ≠ 0) (hd : Q.totalDegree ≤ d) :
    avg (fun x => ind (eval x Q = 0)) ≤ (d : ℝ) / p := by
  rw [avg_ind]
  have h := schwartz_zippel_totalDegree hne (univ : Finset (ZMod p))
  simp [Fintype.piFinset_univ] at h
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h' : (((univ.filter (fun x => eval x Q = 0)).card : ℝ) / (p : ℝ)^n)
      ≤ (Q.totalDegree : ℝ) / p := by simpa using (NNRat.cast_le (K := ℝ)).mpr h
  simpa using h'.trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity))

namespace Input
variable {n k : ℕ} (P : Input n k)

/-- Each unordered pair is represented once, with its smaller index in Fin j. -/
def earlier (j : Fin k) (i : Fin j.val) : Fin k := ⟨i.val, i.isLt.trans j.isLt⟩

noncomputable def separationPoly (q : ℕ) : MvPolynomial (Fin n) (ZMod q) :=
  (∏ j, red q (P.h j)) * ∏ j, ∏ i : Fin j.val, red q (P.cross (earlier j i) j)

theorem separationPoly_ne_zero {q w : ℕ} [Fact q.Prime] (hh : P.HeightLE w)
    (hc : P.Condensed) (hw : w < q) : P.separationPoly q ≠ 0 := by
  classical
  apply mul_ne_zero
  · exact prod_ne_zero_iff.mpr fun j _ => red_ne_zero (hc.1 j) (hh.1 j).2 hw
  · apply prod_ne_zero_iff.mpr
    intro j _
    apply prod_ne_zero_iff.mpr
    intro i _
    have hij : earlier j i ≠ j := Fin.ne_of_lt i.isLt
    exact red_ne_zero (hc.2 _ _ hij) (hh.2 _ _ hij) hw

theorem separationPoly_degree {q d : ℕ} (hd : P.DegreeLE d) :
    (P.separationPoly q).totalDegree ≤ k*d + (k.choose 2)*(2*d) := by
  classical
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add
  · apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ : Fin k, d := sum_le_sum fun i _ => (red_degree_le q _).trans (hd i).2.2
      _ = k*d := by simp
  · apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ j : Fin k, j.val * (2*d) := by
        apply sum_le_sum
        intro j _
        apply (totalDegree_finsetProd ..).trans
        calc
          _ ≤ ∑ _ : Fin j.val, 2*d := by
            apply sum_le_sum
            intro i _
            apply (red_degree_le q _).trans
            apply (totalDegree_sub ..).trans
            apply max_le <;> apply (totalDegree_mul ..).trans
            · have := (hd (earlier j i)).2.1
              have := (hd j).2.2
              omega
            · have := (hd j).2.1
              have := (hd (earlier j i)).2.2
              omega
          _ = _ := by simp
      _ = _ := by rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => i) k, sum_range_id, Nat.choose_two_right]

theorem good_denominators {q : ℕ} [Fact q.Prime] {v : Fin n → ZMod q}
    (hv : eval v (P.separationPoly q) ≠ 0) (j : Fin k) : eval v (red q (P.h j)) ≠ 0 := by
  classical
  simp only [separationPoly, map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hv
  exact hv.1 j (mem_univ _)

theorem good_exponents {q : ℕ} [Fact q.Prime] {v : Fin n → ZMod q}
    (hv : eval v (P.separationPoly q) ≠ 0) : Function.Injective (P.exponent v) := by
  classical
  have hn := P.good_denominators hv
  have hcross : ∀ i j : Fin k, i < j → P.exponent v i ≠ P.exponent v j := by
    intro i j hij he
    have hh := hv
    simp only [separationPoly, map_mul, map_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hh
    have h := hh.2 j (mem_univ _) ⟨i.val, hij⟩ (mem_univ _)
    change eval v (red q (P.cross i j)) ≠ 0 at h
    apply h
    simp only [exponent, div_eq_div_iff (hn i) (hn j)] at he
    simpa [red, cross, sub_eq_zero, mul_comm, mul_left_comm, mul_assoc] using he
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h => hcross j i h he.symm))
    (le_of_not_gt (fun h => hcross i j h he))

end Input
end NTT.PIT
