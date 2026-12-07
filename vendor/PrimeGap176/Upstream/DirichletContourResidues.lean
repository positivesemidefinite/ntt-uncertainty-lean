/-
Adapted from OpenAI, PrimeGaps186 (Apache-2.0), commit 61340d0.
See LICENSE-Apache-2.0.txt and NOTICE-PrimeGaps186.md.
Ported selected declarations to Mathlib v4.32.1.
-/
import PrimeGap176.Upstream.DirichletZeroCounts

noncomputable section

namespace PrimeGap186
open Filter
open scoped Topology

private theorem logDeriv_congr_nhds {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) :
    logDeriv f =ᶠ[𝓝 x] logDeriv g := h.deriv.div h
end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Set

noncomputable def dirichletExplicitFormulaKernel (x : ℝ) (rho : ℂ) : ℂ :=
  dslope (fun s : ℂ => Complex.exp (s * (Real.log x : ℂ))) 0 rho

@[simp]
theorem dirichletExplicitFormulaKernel_zero (x : ℝ) :
    dirichletExplicitFormulaKernel x 0 = (Real.log x : ℂ) := by
  rw [dirichletExplicitFormulaKernel, dslope_same]
  rw [Complex.exp_eq_exp_ℂ]
  change deriv (fun s : ℂ => NormedSpace.exp (s • (Real.log x : ℂ))) 0 = _
  rw [(hasDerivAt_exp_smul_const (Real.log x : ℂ) (0 : ℂ)).deriv]
  simp

theorem mul_dirichletExplicitFormulaKernel (x : ℝ) (rho : ℂ) :
    rho * dirichletExplicitFormulaKernel x rho =
      Complex.exp (rho * (Real.log x : ℂ)) - 1 := by
  simpa [dirichletExplicitFormulaKernel, smul_eq_mul] using
    (sub_smul_dslope
      (fun s : ℂ => Complex.exp (s * (Real.log x : ℂ))) (0 : ℂ) rho)

theorem dirichletExplicitFormulaKernel_eq_cpow_sub_one_div
    {x : ℝ} (hx : 0 < x) {rho : ℂ} (hrho : rho ≠ 0) :
    dirichletExplicitFormulaKernel x rho =
      ((x : ℂ) ^ rho - 1) / rho := by
  rw [dirichletExplicitFormulaKernel, dslope_of_ne _ hrho]
  simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul]
  rw [zero_mul, Complex.exp_zero]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
  rw [← Complex.ofReal_log hx.le, div_eq_mul_inv]
  ring_nf

theorem differentiable_dirichletExplicitFormulaKernel (x : ℝ) :
    Differentiable ℂ (dirichletExplicitFormulaKernel x) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 <| by
    rw [Complex.exp_eq_exp_ℂ]
    simpa only [smul_eq_mul] using
      (differentiable_exp_smul_const ℂ (Real.log x : ℂ)).differentiableOn

theorem logDeriv_sub_pow_mul
    {rho z : ℂ} {g : ℂ -> ℂ} (m : ℕ)
    (hz : z ≠ rho) (hg0 : g z ≠ 0) (hg : DifferentiableAt ℂ g z) :
    logDeriv (fun w : ℂ => (w - rho) ^ m * g w) z =
      (m : ℂ) / (z - rho) + logDeriv g z := by
  rw [logDeriv_mul (f := fun w : ℂ => (w - rho) ^ m) (g := g) z
    (pow_ne_zero m (sub_ne_zero.mpr hz)) hg0 (by fun_prop) hg,
    logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

theorem AnalyticAt.exists_eventually_logDeriv_eq_order_div_add
    {f : ℂ -> ℂ} {rho : ℂ} (hf : AnalyticAt ℂ f rho)
    (hfinite : analyticOrderAt f rho ≠ ⊤) :
    ∃ g : ℂ -> ℂ,
      AnalyticAt ℂ g rho ∧ g rho ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] rho,
        logDeriv f z =
          (analyticOrderNatAt f rho : ℂ) / (z - rho) + logDeriv g z := by
  obtain ⟨g, hg, hg0, hfactor⟩ := hf.analyticOrderAt_ne_top.mp hfinite
  have hfactor' : f =ᶠ[𝓝 rho] fun z =>
      (z - rho) ^ analyticOrderNatAt f rho * g z := by
    simpa [smul_eq_mul] using hfactor
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [(logDeriv_congr_nhds hfactor').filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z hlog hgne hgdiff hz
  rw [hlog]
  exact logDeriv_sub_pow_mul _ (by simpa using hz) hgne hgdiff.differentiableAt

theorem AnalyticAt.tendsto_sub_mul_logDeriv
    {f : ℂ -> ℂ} {rho : ℂ} (hf : AnalyticAt ℂ f rho)
    (hfinite : analyticOrderAt f rho ≠ ⊤) :
    Tendsto (fun z => (z - rho) * logDeriv f z) (𝓝[≠] rho)
      (𝓝 (analyticOrderNatAt f rho : ℂ)) := by
  obtain ⟨g, hg, hg0, hexpansion⟩ :=
    AnalyticAt.exists_eventually_logDeriv_eq_order_div_add
      hf hfinite
  have hlog : ContinuousAt (logDeriv g) rho :=
    hg.deriv.continuousAt.div hg.continuousAt hg0
  have hsub : Tendsto (fun z : ℂ => z - rho) (𝓝[≠] rho) (𝓝 0) := by
    have h :=
      (show ContinuousAt (fun z : ℂ => z - rho) rho by fun_prop).tendsto
        |>.mono_left (show 𝓝[≠] rho ≤ 𝓝 rho from nhdsWithin_le_nhds)
    simpa using h
  have hrem :
      Tendsto (fun z => (z - rho) * logDeriv g z) (𝓝[≠] rho) (𝓝 0) := by
    simpa using hsub.mul (hlog.tendsto.mono_left nhdsWithin_le_nhds)
  apply Tendsto.congr'
    (hexpansion.and self_mem_nhdsWithin |>.mono fun z hz => by
      have hne : z - rho ≠ 0 := sub_ne_zero.mpr (by simpa using hz.2)
      rw [hz.1, mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hne])
  simpa using tendsto_const_nhds.add hrem

theorem tendsto_sub_mul_logDeriv_LFunction
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    (hchi : chi ≠ 1) (rho : ℂ) :
    Tendsto
      (fun z => (z - rho) *
        logDeriv (DirichletCharacter.LFunction chi) z)
      (𝓝[≠] rho)
      (𝓝 (analyticOrderNatAt
        (DirichletCharacter.LFunction chi) rho : ℂ)) :=
  AnalyticAt.tendsto_sub_mul_logDeriv
    ((DirichletCharacter.differentiable_LFunction hchi).analyticAt rho)
    (analyticOrderAt_LFunction_ne_top hchi rho)

noncomputable def dirichletExplicitFormulaIntegrand
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (s : ℂ) : ℂ :=
  -logDeriv (DirichletCharacter.LFunction chi) s *
    dirichletExplicitFormulaKernel x s

noncomputable def dirichletExplicitFormulaZeroResidue
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (rho : ℂ) : ℂ :=
  -(analyticOrderNatAt (DirichletCharacter.LFunction chi) rho : ℂ) *
    dirichletExplicitFormulaKernel x rho

@[simp]
theorem dirichletExplicitFormulaZeroResidue_zero
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N) (x : ℝ) :
    dirichletExplicitFormulaZeroResidue chi x 0 =
      -(analyticOrderNatAt
          (DirichletCharacter.LFunction chi) 0 : ℂ) *
        (Real.log x : ℂ) := by
  simp [dirichletExplicitFormulaZeroResidue]

theorem tendsto_sub_mul_dirichletExplicitFormulaIntegrand
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    (hchi : chi ≠ 1) (x : ℝ) (rho : ℂ) :
    Tendsto
      (fun s => (s - rho) * dirichletExplicitFormulaIntegrand chi x s)
      (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaZeroResidue chi x rho)) := by
  have hkernel : Tendsto
      (dirichletExplicitFormulaKernel x) (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaKernel x rho)) :=
    (differentiable_dirichletExplicitFormulaKernel x).continuous
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimit :=
    (tendsto_sub_mul_logDeriv_LFunction hchi rho).neg.mul hkernel
  rw [dirichletExplicitFormulaZeroResidue]
  exact hlimit.congr' (Filter.Eventually.of_forall fun s => by
    simp only [dirichletExplicitFormulaIntegrand]
    ring)

theorem differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    (hchi : chi ≠ 1) (x : ℝ) {s : ℂ}
    (hs : DirichletCharacter.LFunction chi s ≠ 0) :
    DifferentiableAt ℂ (dirichletExplicitFormulaIntegrand chi x) s := by
  have hL : AnalyticAt ℂ (DirichletCharacter.LFunction chi) s :=
    (DirichletCharacter.differentiable_LFunction hchi).analyticAt s
  have hLog : AnalyticAt ℂ
      (logDeriv (DirichletCharacter.LFunction chi)) s := by
    change AnalyticAt ℂ
      (fun z => deriv (DirichletCharacter.LFunction chi) z /
        DirichletCharacter.LFunction chi z) s
    exact hL.deriv.div hL hs
  exact hLog.differentiableAt.neg.mul
    (differentiable_dirichletExplicitFormulaKernel x s)

noncomputable def dirichletExplicitFormulaPrincipalPoleResidue
    (x : ℝ) : ℂ :=
  dirichletExplicitFormulaKernel x 1

theorem dirichletExplicitFormulaPrincipalPoleResidue_eq_sub_one
    {x : ℝ} (hx : 0 < x) :
    dirichletExplicitFormulaPrincipalPoleResidue x = (x : ℂ) - 1 := by
  simpa [dirichletExplicitFormulaPrincipalPoleResidue] using
    (dirichletExplicitFormulaKernel_eq_cpow_sub_one_div
      hx (rho := (1 : ℂ)) one_ne_zero)

theorem tendsto_sub_one_mul_neg_logDeriv_principal_LFunction
    {N : ℕ} [NeZero N] :
    Tendsto
      (fun s => (s - 1) *
        (-logDeriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ N)) s))
      (nhdsWithin (1 : ℂ) {1}ᶜ)
      (𝓝 1) := by
  let L : ℂ → ℂ :=
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
  let G : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ N
  have hGdiff : Differentiable ℂ G := by
    simpa [G] using DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  have hGone : G 1 ≠ 0 := by
    simpa [G] using
      DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
  have hGreg : Tendsto (fun s => logDeriv G s) (𝓝 (1 : ℂ))
      (𝓝 (logDeriv G 1)) := by
    have hderiv : Continuous (deriv G) :=
      hGdiff.contDiff.continuous_deriv le_rfl
    change Tendsto (deriv G / G) (𝓝 (1 : ℂ))
      (𝓝 ((deriv G / G) 1))
    exact (hderiv.continuousAt.div
      hGdiff.continuous.continuousAt hGone).tendsto
  have hGregNeg : Tendsto (fun s => -logDeriv G s) (𝓝 (1 : ℂ))
      (𝓝 (-logDeriv G 1)) :=
    hGreg.neg
  have hzero : Tendsto (fun s : ℂ => s - 1)
      (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 0) := by
    have hid : Tendsto (fun s : ℂ => s)
        (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hone : Tendsto (fun _ : ℂ => (1 : ℂ))
        (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) :=
      tendsto_const_nhds
    simpa using hid.sub hone
  have hlimit : Tendsto
      (fun s => (s - 1) * (-logDeriv G s) + 1)
      (nhdsWithin (1 : ℂ) {1}ᶜ) (𝓝 1) := by
    simpa using
      (hzero.mul (hGregNeg.mono_left nhdsWithin_le_nhds)).add
        tendsto_const_nhds
  have hGne : ∀ᶠ s in 𝓝 (1 : ℂ), G s ≠ 0 :=
    hGdiff.continuous.continuousAt.eventually_ne hGone
  refine hlimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hGne.filter_mono nhdsWithin_le_nhds] with s hs hGs
  have hsOne : s ≠ 1 := by simpa using hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hsOne
  have hregularized : G s = (s - 1) * L s := by
    dsimp only [G, L]
    rw [DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hsOne]
  have hL : L s ≠ 0 := by
    intro hzeroL
    rw [hzeroL, mul_zero] at hregularized
    exact hGs hregularized
  have hderivRegularized :
      deriv G s = (s - 1) * deriv L s + L s := by
    simpa [G, L] using
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hsOne
  have hrelation :
      -logDeriv L s = -logDeriv G s + 1 / (s - 1) := by
    rw [logDeriv_apply, logDeriv_apply, hderivRegularized,
      hregularized]
    field_simp [hsub, hL]
    ring
  rw [hrelation]
  field_simp [hsub]

theorem tendsto_sub_one_mul_dirichletExplicitFormulaIntegrand_one
    {N : ℕ} [NeZero N] (x : ℝ) :
    Tendsto
      (fun s => (s - 1) *
        dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ N) x s)
      (nhdsWithin (1 : ℂ) {1}ᶜ)
      (𝓝 (dirichletExplicitFormulaPrincipalPoleResidue x)) := by
  have hkernel : Tendsto
      (dirichletExplicitFormulaKernel x)
      (nhdsWithin (1 : ℂ) {1}ᶜ)
      (𝓝 (dirichletExplicitFormulaKernel x 1)) :=
    (differentiable_dirichletExplicitFormulaKernel x).continuous
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [dirichletExplicitFormulaIntegrand,
    dirichletExplicitFormulaPrincipalPoleResidue, mul_assoc] using
    (tendsto_sub_one_mul_neg_logDeriv_principal_LFunction
      (N := N)).mul hkernel

theorem differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
    {N : ℕ} [NeZero N] (x : ℝ) {s : ℂ} (hsOne : s ≠ 1)
    (hs : DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ N) s ≠ 0) :
    DifferentiableAt ℂ
      (dirichletExplicitFormulaIntegrand
        (1 : DirichletCharacter ℂ N) x) s := by
  have hLDiff : DifferentiableOn ℂ
      (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N)) ({1}ᶜ : Set ℂ) := by
    intro z hz
    exact (DirichletCharacter.differentiableAt_LFunction
      (1 : DirichletCharacter ℂ N) z
        (.inl (by simpa using hz))).differentiableWithinAt
  have hL : AnalyticAt ℂ
      (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N)) s :=
    (hLDiff.analyticOnNhd isOpen_compl_singleton) s (by simpa)
  have hLog : AnalyticAt ℂ
      (logDeriv (DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N))) s := by
    change AnalyticAt ℂ
      (fun z => deriv (DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ N)) z /
        DirichletCharacter.LFunction
          (1 : DirichletCharacter ℂ N) z) s
    exact hL.deriv.div hL hs
  exact hLog.differentiableAt.neg.mul
    (differentiable_dirichletExplicitFormulaKernel x s)

theorem tendsto_sub_mul_dirichletExplicitFormulaIntegrand_one_of_ne_one
    {N : ℕ} [NeZero N] (x : ℝ) (rho : ℂ) (hrho : rho ≠ 1) :
    Tendsto
      (fun s => (s - rho) *
        dirichletExplicitFormulaIntegrand
          (1 : DirichletCharacter ℂ N) x s)
      (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaZeroResidue
        (1 : DirichletCharacter ℂ N) x rho)) := by
  let L : ℂ → ℂ :=
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
  have hL : AnalyticOnNhd ℂ L ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_)
      isOpen_compl_singleton
    exact (DirichletCharacter.differentiableAt_LFunction
      (1 : DirichletCharacter ℂ N) z
        (.inl (by simpa using hz))).differentiableWithinAt
  have htwoMem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hrhoMem : rho ∈ ({1}ᶜ : Set ℂ) := by simpa
  have htwo : L (2 : ℂ) ≠ 0 := by
    dsimp only [L]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ N) (.inr (by norm_num)) (by norm_num)
  have htwoFinite : analyticOrderAt L (2 : ℂ) ≠ ⊤ := by
    rw [(hL 2 htwoMem).analyticOrderAt_eq_zero.mpr htwo]
    exact WithTop.zero_ne_top
  have hfinite : analyticOrderAt L rho ≠ ⊤ :=
    hL.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 1).isPreconnected
      htwoMem hrhoMem htwoFinite
  have hlog : Tendsto
      (fun s => (s - rho) * logDeriv L s)
      (𝓝[≠] rho)
      (𝓝 (analyticOrderNatAt L rho : ℂ)) :=
    AnalyticAt.tendsto_sub_mul_logDeriv
      (hL rho hrhoMem) hfinite
  have hkernel : Tendsto
      (dirichletExplicitFormulaKernel x) (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaKernel x rho)) :=
    (differentiable_dirichletExplicitFormulaKernel x).continuous
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimit := hlog.neg.mul hkernel
  rw [dirichletExplicitFormulaZeroResidue]
  exact hlimit.congr' (Filter.Eventually.of_forall fun s => by
    dsimp only [L]
    simp only [dirichletExplicitFormulaIntegrand]
    ring)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

noncomputable def dirichletExplicitFormulaCandidateContribution
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (rho : ℂ) : ℂ := by
  classical
  exact if chi = 1 ∧ rho = 1 then
      dirichletExplicitFormulaPrincipalPoleResidue x
    else
      dirichletExplicitFormulaZeroResidue chi x rho

noncomputable def dirichletExplicitFormulaCandidateSingularitiesFinset
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (z w : ℂ) : Finset ℂ :=
  (dirichletExplicitFormulaCandidateSingularities_finite chi z w).toFinset

@[simp]
theorem mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff
    {N : ℕ} [NeZero N] {chi : DirichletCharacter ℂ N}
    {z w rho : ℂ} :
    rho ∈ dirichletExplicitFormulaCandidateSingularitiesFinset chi z w ↔
      rho ∈ ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
               (((chi) = 1 ∧ pntCandidate = 1) ∨
                 ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                   DirichletCharacter.LFunction (chi) pntCandidate = 0))}) := by
  simp [dirichletExplicitFormulaCandidateSingularitiesFinset]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

theorem one_lt_conductor_of_ne_one
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi ≠ 1) :
    1 < chi.conductor := by
  have := chi.conductor_ne_zero
  have := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hchi
  omega

theorem norm_character_mul_cpow_neg_le_half
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖psi p * (p : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := one_le_two.trans hp2
  have hpow : (2 : ℝ) ≤ (p : ℝ) ^ s.re := by
    calc
      (2 : ℝ) ≤ p := hp2
      _ = (p : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (p : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hp1 hs
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re,
    Real.rpow_neg (Nat.cast_nonneg p)]
  calc
    ‖psi p‖ * ((p : ℝ) ^ s.re)⁻¹ ≤
        1 * ((p : ℝ) ^ s.re)⁻¹ :=
      mul_le_mul_of_nonneg_right (psi.norm_le_one p)
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg p) _))
    _ ≤ (1 / 2 : ℝ) := by
      simpa [one_div] using
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow)

theorem norm_logDeriv_inducingEulerFactor_le_log
    {d : ℕ} (psi : DirichletCharacter ℂ d)
    (p : ℕ) (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (fun z : ℂ =>
        1 - psi p * (p : ℂ) ^ (-z)) s‖ ≤ Real.log p := by
  let w : ℂ := psi p * (p : ℂ) ^ (-s)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hwNorm : ‖w‖ ≤ (1 / 2 : ℝ) :=
    norm_character_mul_cpow_neg_le_half psi p hp s hs
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w‖ := by
    have hreverse := norm_sub_norm_le (1 : ℂ) w
    norm_num at hreverse
    linarith
  have hdenPos : 0 < ‖(1 : ℂ) - w‖ := by linarith
  have hpowDeriv :=
    (hasDerivAt_neg' s).const_cpow (c := (p : ℂ))
      (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hfactorDeriv := (hasDerivAt_const s (1 : ℂ)).sub
    (hpowDeriv.const_mul (psi p))
  have hderiv :
      deriv (fun z : ℂ => 1 - psi p * (p : ℂ) ^ (-z)) s =
        psi p * (p : ℂ) ^ (-s) * Complex.log p := by
    have hd := hfactorDeriv.deriv
    change deriv (fun z : ℂ => 1 - psi p * (p : ℂ) ^ (-z)) s = _ at hd
    calc
      _ = 0 - psi p * ((p : ℂ) ^ (-s) * Complex.log p * -1) := hd
      _ = _ := by ring
  have hlogNorm : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg]
    exact Real.log_nonneg hp1
  rw [logDeriv_apply, hderiv, norm_div, norm_mul, hlogNorm]
  change ‖w‖ * Real.log p / ‖(1 : ℂ) - w‖ ≤ Real.log p
  apply (div_le_iff₀ hdenPos).2
  have hwDen : ‖w‖ ≤ ‖(1 : ℂ) - w‖ := hwNorm.trans hden
  simpa [mul_comm] using
    mul_le_mul_of_nonneg_right hwDen (Real.log_nonneg hp1)

theorem norm_logDeriv_inducingEulerProduct_le_log
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (inducingEulerProduct chi) s‖ ≤ Real.log q := by
  change ‖logDeriv (fun z : ℂ =>
    ∏ p ∈ q.primeFactors,
      (1 - chi.primitiveCharacter p * (p : ℂ) ^ (-z))) s‖ ≤ _
  rw [logDeriv_prod]
  · calc
      _ ≤ ∑ p ∈ q.primeFactors, Real.log p :=
        norm_sum_le_of_le _ fun p hp =>
          norm_logDeriv_inducingEulerFactor_le_log
            chi.primitiveCharacter p (Nat.prime_of_mem_primeFactors hp) s hs
      _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log q := by
        let P : ℕ := ∏ p ∈ q.primeFactors, p
        have hPpos : 0 < P := by
          dsimp [P]
          exact Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).pos
        have hPle : P ≤ q :=
          Nat.le_of_dvd (NeZero.pos q)
            (by simpa [P] using Nat.prod_primeFactors_dvd q)
        have hcast : (P : ℝ) =
            ∏ p ∈ q.primeFactors, (p : ℝ) := by
          simp [P]
        rw [← hcast]
        exact Real.log_le_log (by exact_mod_cast hPpos)
          (by exact_mod_cast hPle)
  · intro p hp
    exact inducingEulerFactor_ne_zero_of_re_pos chi.primitiveCharacter p
      (Nat.prime_of_mem_primeFactors hp) s (zero_lt_one.trans_le hs)
  · intro p hp
    exact differentiableAt_inducingEulerFactor chi.primitiveCharacter p
      (Nat.prime_of_mem_primeFactors hp) s

theorem isNonprincipalNontrivialLFunctionZero_iff
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (rho : ℂ) :
    (chi ≠ 1 ∧
      DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ↔
      chi ≠ 1 ∧
        DirichletCharacter.LFunction chi rho = 0 ∧
          0 < rho.re ∧ rho.re < 1 := by
  constructor
  · rintro ⟨hchi, hcompleted⟩
    have hprimitive :
        (1 < chi.conductor ∧ chi.primitiveCharacter.IsPrimitive ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) :=
      ⟨one_lt_conductor_of_ne_one chi hchi,
        chi.primitiveCharacter_isPrimitive, hcompleted⟩
    have hordinary :=
      (isPrimitiveNontrivialLFunctionZero_iff
        chi.primitiveCharacter rho).1 hprimitive
    refine ⟨hchi, ?_, hordinary.2.2.2.1, hordinary.2.2.2.2⟩
    rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
      (.inl hchi),
      hordinary.2.2.1, zero_mul]
  · rintro ⟨hchi, hzero, hre0, hre1⟩
    have hprimitiveZero :
        DirichletCharacter.LFunction chi.primitiveCharacter rho = 0 := by
      rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
        (.inl hchi)] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right
        (inducingEulerProduct_ne_zero_of_re_pos chi hre0)
    have hprimitive :
        (1 < chi.conductor ∧ chi.primitiveCharacter.IsPrimitive ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) :=
      (isPrimitiveNontrivialLFunctionZero_iff
        chi.primitiveCharacter rho).2
          ⟨one_lt_conductor_of_ne_one chi hchi,
            chi.primitiveCharacter_isPrimitive,
            hprimitiveZero, hre0, hre1⟩
    exact ⟨hchi, hprimitive.2.2⟩

theorem norm_logDeriv_LFunction_sub_inducingPrimitive_le_log
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖logDeriv (DirichletCharacter.LFunction chi) s -
        logDeriv
          (DirichletCharacter.LFunction chi.primitiveCharacter) s‖ ≤
      Real.log (q : ℝ) := by
  let P : ℂ → ℂ := inducingEulerProduct chi
  have heq : DirichletCharacter.LFunction chi =ᶠ[𝓝 s]
      fun z => DirichletCharacter.LFunction chi.primitiveCharacter z * P z :=
    Eventually.of_forall fun z => by
      simpa [P] using
        LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
          (.inl hchi)
  have hPne : P s ≠ 0 := by
    simpa [P] using inducingEulerProduct_ne_zero_of_re_pos chi
      (zero_lt_one.trans_le hs)
  have hpsiNe :
      DirichletCharacter.LFunction chi.primitiveCharacter s ≠ 0 :=
    chi.primitiveCharacter.LFunction_ne_zero_of_one_le_re
      (.inl (primitiveCharacter_ne_one_of_ne_one chi hchi)) hs
  have hlog :
      logDeriv (DirichletCharacter.LFunction chi) s =
        logDeriv (DirichletCharacter.LFunction chi.primitiveCharacter) s +
          logDeriv P s := by
    calc
      logDeriv (DirichletCharacter.LFunction chi) s =
          logDeriv (fun z =>
            DirichletCharacter.LFunction chi.primitiveCharacter z * P z) s := by
        rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq,
          heq.self_of_nhds]
      _ = logDeriv
            (DirichletCharacter.LFunction chi.primitiveCharacter) s +
          logDeriv P s :=
        logDeriv_mul s hpsiNe hPne
          (DirichletCharacter.differentiable_LFunction
            (primitiveCharacter_ne_one_of_ne_one chi hchi) s)
          (by simpa [P] using differentiable_inducingEulerProduct chi s)
  rw [hlog, add_sub_cancel_left]
  simpa [P] using norm_logDeriv_inducingEulerProduct_le_log chi s hs

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] inducingEulerProductConductorNeZero

theorem isDirichletNontrivialLFunctionZero_iff_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (rho : ℂ) :
    (DirichletCharacter.LFunction chi rho = 0 ∧
      0 < rho.re ∧ rho.re < 1) ↔
      (DirichletCharacter.LFunction chi.primitiveCharacter rho = 0 ∧
        0 < rho.re ∧ rho.re < 1) := by
  by_cases hrhoOne : rho = 1
  · subst rho
    simp
  · constructor
    · rintro ⟨hzero, hre0, hre1⟩
      have hfactor :=
        LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
          (.inr hrhoOne)
      rw [hfactor] at hzero
      exact ⟨(mul_eq_zero.mp hzero).resolve_right
        (inducingEulerProduct_ne_zero_of_re_pos chi hre0), hre0, hre1⟩
    · rintro ⟨hzero, hre0, hre1⟩
      refine ⟨?_, hre0, hre1⟩
      rw [LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
        (.inr hrhoOne), hzero, zero_mul]

theorem
    analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) {rho : ℂ}
    (hguard : chi ≠ 1 ∨ rho ≠ 1) (hrho : 0 < rho.re) :
    analyticOrderNatAt (DirichletCharacter.LFunction chi) rho =
      analyticOrderNatAt
        (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
  let P : ℂ → ℂ := inducingEulerProduct chi
  have heq : DirichletCharacter.LFunction chi =ᶠ[𝓝 rho]
      fun z => DirichletCharacter.LFunction chi.primitiveCharacter z * P z := by
    rcases hguard with hchi | hrhoOne
    · exact Eventually.of_forall fun z => by
        simpa [P] using
          LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
            (.inl hchi)
    · filter_upwards [eventually_ne_nhds hrhoOne] with z hz
      simpa [P] using
        LFunction_eq_inducingPrimitive_mul_inducingEulerProduct chi
          (.inr hz)
  have hprimitiveGuard : rho ≠ 1 ∨ chi.primitiveCharacter ≠ 1 := by
    rcases hguard with hchi | hrhoOne
    · exact .inr (primitiveCharacter_ne_one_of_ne_one chi hchi)
    · exact .inl hrhoOne
  have hprimitive : AnalyticAt ℂ
      (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
    rcases hprimitiveGuard with hrhoOne | hpsi
    · have hdiff : DifferentiableOn ℂ
          (DirichletCharacter.LFunction chi.primitiveCharacter) ({1}ᶜ : Set ℂ) := by
        intro z hz
        exact (DirichletCharacter.differentiableAt_LFunction
          chi.primitiveCharacter z (.inl (by simpa using hz))).differentiableWithinAt
      exact hdiff.analyticAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hrhoOne))
    · exact (DirichletCharacter.differentiable_LFunction hpsi).analyticAt rho
  have hP : AnalyticAt ℂ P rho := by
    simpa [P] using (differentiable_inducingEulerProduct chi).analyticAt rho
  have hPne : P rho ≠ 0 := by
    simpa [P] using inducingEulerProduct_ne_zero_of_re_pos chi hrho
  apply congrArg ENat.toNat
  rw [analyticOrderAt_congr heq]
  change analyticOrderAt (DirichletCharacter.LFunction chi.primitiveCharacter * P) rho = _
  rw [analyticOrderAt_mul hprimitive hP, hP.analyticOrderAt_eq_zero.mpr hPne, add_zero]

noncomputable def dirichletNontrivialLFunctionZerosFinset
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ := by
  classical
  exact (dirichletExplicitFormulaCandidateSingularitiesFinset chi
    ((0 : ℂ) - |T| * I) ((1 : ℂ) + |T| * I)).filter
      (fun rho : ℂ =>
        DirichletCharacter.LFunction chi rho = 0 ∧
          0 < rho.re ∧ rho.re < 1)

@[simp]
theorem mem_dirichletNontrivialLFunctionZerosFinset_iff
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    {T : ℝ} {rho : ℂ} :
    rho ∈ dirichletNontrivialLFunctionZerosFinset chi T ↔
      (DirichletCharacter.LFunction (chi) (rho) = 0 ∧
         0 < (rho).re ∧ (rho).re < 1) ∧
        |rho.im| ≤ |T| := by
  classical
  rw [dirichletNontrivialLFunctionZerosFinset, Finset.mem_filter,
    mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff,
    mem_dirichletExplicitFormulaCandidateSingularities_iff]
  constructor
  · rintro ⟨⟨hrect, _⟩, hzero⟩
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
    norm_num at hrect
    exact ⟨hzero, (abs_le.mpr hrect.2)⟩
  · rintro ⟨hzero, hheight⟩
    have hrhoOne : rho ≠ 1 := by
      intro hrho
      have hre := congrArg Complex.re hrho
      simp only [one_re] at hre
      exact (lt_irrefl 1) (hre ▸ hzero.2.2)
    refine ⟨⟨?_, Or.inr ⟨Or.inl hrhoOne, hzero.1⟩⟩, hzero⟩
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    norm_num
    exact ⟨⟨hzero.2.1.le, hzero.2.2.le⟩, abs_le.mp hheight⟩

theorem dirichletNontrivialLFunctionZerosFinset_eq_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (T : ℝ) :
    dirichletNontrivialLFunctionZerosFinset chi T =
      dirichletNontrivialLFunctionZerosFinset chi.primitiveCharacter T := by
  classical
  ext rho
  rw [mem_dirichletNontrivialLFunctionZerosFinset_iff,
    mem_dirichletNontrivialLFunctionZerosFinset_iff,
    isDirichletNontrivialLFunctionZero_iff_inducingPrimitive]

noncomputable def dirichletNontrivialZeroKernelSum
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  ∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
    (analyticOrderNatAt
      (DirichletCharacter.LFunction chi) rho : ℂ) *
        dirichletExplicitFormulaKernel x rho

theorem dirichletNontrivialZeroKernelSum_eq_inducingPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    dirichletNontrivialZeroKernelSum chi x T =
      dirichletNontrivialZeroKernelSum chi.primitiveCharacter x T := by
  classical
  rw [dirichletNontrivialZeroKernelSum,
    dirichletNontrivialZeroKernelSum,
    dirichletNontrivialLFunctionZerosFinset_eq_inducingPrimitive chi T]
  apply Finset.sum_congr rfl
  intro rho hrho
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    simp only [one_re] at hre
    exact (lt_irrefl 1) (hre ▸ hzero.2.2)
  rw [analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard
    chi (.inr hrhoOne) hzero.2.1]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex
attribute [local instance] inducingEulerProductConductorNeZero

theorem analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    {rho : ℂ} (hrho : 0 < rho.re) :
    analyticOrderNatAt (DirichletCharacter.LFunction chi) rho =
      analyticOrderNatAt
        (DirichletCharacter.LFunction chi.primitiveCharacter) rho :=
  analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos_of_guard chi (.inl hchi) hrho

theorem exists_nat_selectedNonprincipalNontrivialZeros_sum_sub_le_re_logDeriv_LFunction :
    ∃ A : ℕ, 37 ≤ A ∧
      ∀ (q : ℕ) [NeZero q]
        (chi : DirichletCharacter ℂ q), chi ≠ 1 →
          ∀ (t sigma : ℝ) (Z : ℂ →₀ ℕ),
            1 ≤ sigma → sigma ≤ 2 →
              (∀ rho ∈ Z.support,
                (chi ≠ 1 ∧
                  DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ∧
                  |rho.im - t| ≤ 1) →
                (∀ rho : ℂ,
                  Z rho ≤ analyticOrderNatAt
                    (DirichletCharacter.LFunction chi) rho) →
                  Z.sum (fun rho m =>
                      (m : ℝ) *
                        ((((sigma : ℂ) + t * Complex.I) - rho)⁻¹).re) -
                    (16 * (A : ℝ) + 3) *
                        Real.log ((q : ℝ) * (|t| + 2)) / 3 ≤
                    (logDeriv (DirichletCharacter.LFunction chi)
                      ((sigma : ℂ) + t * Complex.I)).re := by
  obtain ⟨A, hA, hprimitive⟩ :=
    exists_nat_selectedPrimitiveNontrivialZeros_sum_sub_le_re_logDeriv_LFunction
  refine ⟨A, hA, ?_⟩
  intro q _ chi hchi t sigma Z hsigma1 hsigma2 hZ hmult
  let s : ℂ := (sigma : ℂ) + t * I
  let T : ℝ := |t| + 2
  let d : ℕ := chi.conductor
  let D : ℂ := logDeriv (DirichletCharacter.LFunction chi) s -
    logDeriv (DirichletCharacter.LFunction chi.primitiveCharacter) s
  have hd1 : 1 < d := by
    simpa [d] using one_lt_conductor_of_ne_one chi hchi
  have hZprimitive :
      ∀ rho ∈ Z.support,
        (1 < chi.conductor ∧ chi.primitiveCharacter.IsPrimitive ∧
          DirichletCharacter.completedLFunction chi.primitiveCharacter rho = 0) ∧
          |rho.im - t| ≤ 1 := by
    intro rho hrho
    exact ⟨⟨hd1, chi.primitiveCharacter_isPrimitive,
      (hZ rho hrho).1.2⟩, (hZ rho hrho).2⟩
  have hmultPrimitive :
      ∀ rho : ℂ,
        Z rho ≤ analyticOrderNatAt
          (DirichletCharacter.LFunction chi.primitiveCharacter) rho := by
    intro rho
    by_cases hz : Z rho = 0
    · simp [hz]
    · have hrho : rho ∈ Z.support := Finsupp.mem_support_iff.mpr hz
      have hre0 : 0 < rho.re :=
        ((isNonprincipalNontrivialLFunctionZero_iff chi rho).1
          (hZ rho hrho).1).2.2.1
      rw [← analyticOrderNatAt_LFunction_eq_inducingPrimitive_of_re_pos
        chi hchi hre0]
      exact hmult rho
  have hsre : 1 ≤ s.re := by simpa [s] using hsigma1
  have hpsiNe :
      DirichletCharacter.LFunction chi.primitiveCharacter s ≠ 0 :=
    chi.primitiveCharacter.LFunction_ne_zero_of_one_le_re
      (.inl (primitiveCharacter_ne_one_of_ne_one chi hchi)) hsre
  have hprimitiveBound := hprimitive d hd1 chi.primitiveCharacter
    chi.primitiveCharacter_isPrimitive t sigma Z hsigma1 hsigma2 hpsiNe
    hZprimitive hmultPrimitive
  have hcomparison : ‖D‖ ≤ Real.log (q : ℝ) := by
    simpa [D] using
      norm_logDeriv_LFunction_sub_inducingPrimitive_le_log chi hchi hsre
  have hDre : -Real.log (q : ℝ) ≤ D.re := by
    have habs : |D.re| ≤ ‖D‖ := Complex.abs_re_le_norm D
    have hnegabs : -|D.re| ≤ D.re := neg_abs_le D.re
    linarith
  have hidentity :
      (logDeriv (DirichletCharacter.LFunction chi) s).re =
        (logDeriv
          (DirichletCharacter.LFunction chi.primitiveCharacter) s).re +
            D.re := by
    simp only [D, Complex.sub_re]
    ring
  have hT2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    linarith [abs_nonneg t]
  have hTpos : 0 < T := zero_lt_two.trans_le hT2
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (zero_lt_one.trans hd1)
  have hdqNat : d ≤ q := by
    dsimp [d]
    exact Nat.le_of_dvd (NeZero.pos q) chi.conductor_dvd_level
  have hdq : (d : ℝ) ≤ q := by exact_mod_cast hdqNat
  have hprod : (d : ℝ) * T ≤ (q : ℝ) * T :=
    mul_le_mul_of_nonneg_right hdq hTpos.le
  have hlogProd :
      Real.log ((d : ℝ) * T) ≤ Real.log ((q : ℝ) * T) :=
    Real.log_le_log (mul_pos hdpos hTpos) hprod
  have hTone : (1 : ℝ) ≤ T := one_le_two.trans hT2
  have hqT : (q : ℝ) ≤ (q : ℝ) * T := by
    simpa using mul_le_mul_of_nonneg_left hTone hqpos.le
  have hlogq :
      Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * T) :=
    Real.log_le_log hqpos hqT
  have hscaled :
      16 * ((A : ℝ) * Real.log ((d : ℝ) * T)) / 3 +
          Real.log (q : ℝ) ≤
        (16 * (A : ℝ) + 3) * Real.log ((q : ℝ) * T) / 3 := by
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have hmul := mul_le_mul_of_nonneg_left hlogProd
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hA0)
    nlinarith
  have hprim :
      Z.sum (fun rho m =>
        (m : ℝ) * (((s - rho)⁻¹).re)) -
          16 * ((A : ℝ) * Real.log ((d : ℝ) * T)) / 3 ≤
        (logDeriv
          (DirichletCharacter.LFunction chi.primitiveCharacter) s).re := by
    simpa [s, d, T] using hprimitiveBound
  change Z.sum (fun rho m =>
      (m : ℝ) * (((s - rho)⁻¹).re)) -
      (16 * (A : ℝ) + 3) * Real.log ((q : ℝ) * T) / 3 ≤
    (logDeriv (DirichletCharacter.LFunction chi) s).re
  rw [hidentity]
  linarith

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem primitive_LFunction_zero_forces_gammaFactor_zero
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (hright : rho.re ≤ 0)
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    DirichletCharacter.gammaFactor chi rho = 0 := by
  by_contra hgamma
  have hrelationGuard : rho ≠ 0 ∨ q ≠ 1 := by
    by_cases hrho : rho = 0
    · right
      intro hq
      subst q
      rw [hrho, DirichletCharacter.LFunction_modOne_eq,
        riemannZeta_zero] at hzero
      norm_num at hzero
    · exact .inl hrho
  have hcompleted :
      DirichletCharacter.completedLFunction chi rho = 0 := by
    have hquot := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
      chi rho hrelationGuard
    rw [hzero] at hquot
    exact (div_eq_zero_iff.mp hquot.symm).resolve_right hgamma
  have hqzero : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hbase : (q : ℂ) ^ ((1 - rho) - 1 / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hqzero)
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hchi]
    exact one_ne_zero
  have hfun := hchi.completedLFunction_one_sub (1 - rho)
  have hreflectedCompleted :
      DirichletCharacter.completedLFunction chi⁻¹ (1 - rho) = 0 := by
    rw [show 1 - (1 - rho) = rho by ring, hcompleted] at hfun
    exact (mul_eq_zero.mp hfun.symm).resolve_left (mul_ne_zero hbase hroot)
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith
  have hreflectedL :
      DirichletCharacter.LFunction chi⁻¹ (1 - rho) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor chi⁻¹
      (1 - rho) (.inl (sub_ne_zero.mpr (Ne.symm hrhoOne))),
      hreflectedCompleted, zero_div]
  have hreflectedGuard : chi⁻¹ ≠ 1 ∨ (1 - rho) ≠ 1 := by
    by_cases hrho : rho = 0
    · left
      apply inv_ne_one.mpr
      have hq : 1 < q := by
        have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
        have hqne : q ≠ 1 := hrelationGuard.resolve_left (not_ne_iff.mpr hrho)
        omega
      exact character_ne_one_of_isPrimitive hq chi hchi
    · right
      intro h
      apply hrho
      linear_combination -h
  exact (chi⁻¹).LFunction_ne_zero_of_one_le_re hreflectedGuard
    (by simp; linarith) hreflectedL

theorem
    one_half_le_norm_neg_half_add_mul_I_sub_of_LFunction_eq_zero_of_isPrimitive
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (t : ℝ) {rho : ℂ}
    (hzero : DirichletCharacter.LFunction chi rho = 0) :
    (1 / 2 : ℝ) ≤
      ‖(((-1 / 2 : ℝ) : ℂ) + t * Complex.I) - rho‖ := by
  by_contra hsep
  rw [not_le] at hsep
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * I
  have hreNorm : |(-1 / 2 : ℝ) - rho.re| ≤ ‖s - rho‖ := by
    have h := Complex.abs_re_le_norm (s - rho)
    simpa [s] using h
  have hreAbs : |(-1 / 2 : ℝ) - rho.re| < 1 / 2 :=
    hreNorm.trans_lt (by simpa [s] using hsep)
  rw [abs_lt] at hreAbs
  have hrhoLower : (-1 : ℝ) < rho.re := by linarith [hreAbs.1]
  have hrhoUpper : rho.re < 0 := by linarith [hreAbs.2]
  have hgamma := primitive_LFunction_zero_forces_gammaFactor_zero
    chi hchi hrhoUpper.le hzero
  rcases chi.even_or_odd with heven | hodd
  · rw [heven.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
    obtain ⟨n, hn⟩ := hgamma
    have hre := congrArg Complex.re hn
    norm_num at hre
    have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hnzero : n = 0
    · subst n
      norm_num at hre
      linarith
    · have hnOne : (1 : ℝ) ≤ n := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnzero
      linarith
  · rw [hodd.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
    obtain ⟨n, hn⟩ := hgamma
    have hre := congrArg Complex.re hn
    norm_num at hre
    have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem
    primitive_LFunction_eq_zero_iff_origin_of_neg_half_lt_re_of_re_nonpos
    {q : ℕ} [NeZero q]
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    {rho : ℂ} (hleft : -(1 / 2 : ℝ) < rho.re)
    (hright : rho.re ≤ 0) :
    DirichletCharacter.LFunction chi rho = 0 ↔
      rho = 0 ∧ chi ≠ 1 ∧ chi.Even := by
  constructor
  · intro hzero
    have hgamma := primitive_LFunction_zero_forces_gammaFactor_zero
      chi hchi hright hzero
    rcases chi.even_or_odd with heven | hodd
    · have hrho : rho = 0 := by
        rw [heven.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
        obtain ⟨n, hn⟩ := hgamma
        by_cases hnzero : n = 0
        · subst n
          simpa using hn
        · have hnOne : (1 : ℝ) ≤ n := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnzero)
          have hre := congrArg Complex.re hn
          norm_num at hre
          have hrhoLe : rho.re ≤ -2 := by
            rw [hre]
            linarith [hnOne]
          linarith
      refine ⟨hrho, ?_, heven⟩
      intro hchiOne
      have hconductorOne : chi.conductor = 1 :=
        DirichletCharacter.eq_one_iff_conductor_eq_one.mp hchiOne
      have hconductorLevel : chi.conductor = q := hchi
      have hq : q = 1 := hconductorLevel.symm.trans hconductorOne
      subst q
      rw [hrho, DirichletCharacter.LFunction_modOne_eq,
        riemannZeta_zero] at hzero
      norm_num at hzero
    · rw [hodd.gammaFactor_def, Gammaℝ_eq_zero_iff] at hgamma
      obtain ⟨n, hn⟩ := hgamma
      have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hre := congrArg Complex.re hn
      norm_num at hre
      linarith
  · rintro ⟨rfl, hchi, heven⟩
    have hq : q ≠ 1 := fun hq => hchi (chi.level_one' hq)
    change ZMod.LFunction chi 0 = 0
    rw [ZMod.LFunction_apply_zero_of_even heven.to_fun, chi.map_zero' hq,
      neg_zero, zero_div]

theorem analyticOrderNatAt_LFunction_zero_eq_one_of_isPrimitive_even
    {q : ℕ} [NeZero q] (hq : 1 < q)
    (chi : DirichletCharacter ℂ q) (hchi : chi.IsPrimitive)
    (heven : chi.Even) :
    analyticOrderNatAt (DirichletCharacter.LFunction chi) 0 = 1 := by
  let L : ℂ → ℂ := DirichletCharacter.LFunction chi
  let A : ℂ → ℂ := fun s =>
    (q : ℂ) ^ ((1 - s) - 1 / 2) *
      DirichletCharacter.rootNumber chi *
        DirichletCharacter.completedLFunction chi⁻¹ (1 - s)
  have hqne : q ≠ 1 := Nat.ne_of_gt hq
  have hchiNe : chi ≠ 1 := character_ne_one_of_isPrimitive hq chi hchi
  have hinvNe : chi⁻¹ ≠ 1 := inv_ne_one.mpr hchiNe
  have hqzero : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hroot : DirichletCharacter.rootNumber chi ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_rootNumber_of_isPrimitive chi hchi]
    exact one_ne_zero
  have hcompletedOne :
      DirichletCharacter.completedLFunction chi⁻¹ 1 ≠ 0 := by
    intro hzero
    have hrelation :=
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor
        chi⁻¹ 1 (.inr hqne)
    rw [hzero, zero_div] at hrelation
    exact (DirichletCharacter.LFunction_apply_one_ne_zero hinvNe) hrelation
  have hAZero : A 0 ≠ 0 := by
    dsimp only [A]
    simpa using
      (mul_ne_zero
        (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hqzero)) hroot)
        hcompletedOne)
  have hAContinuous : ContinuousAt A 0 := by
    have hpow : ContinuousAt
        (fun s : ℂ => (q : ℂ) ^ ((1 - s) - 1 / 2)) 0 :=
      (by
        change ContinuousAt
          ((fun z : ℂ => (q : ℂ) ^ z) ∘
            (fun s : ℂ => (1 - s) - 1 / 2)) 0
        exact (continuousAt_const_cpow hqzero).comp (by fun_prop))
    have hcompleted : ContinuousAt
        (fun s : ℂ =>
          DirichletCharacter.completedLFunction chi⁻¹ (1 - s)) 0 :=
      (by
        change ContinuousAt
          (DirichletCharacter.completedLFunction chi⁻¹ ∘
            (fun s : ℂ => 1 - s)) 0
        exact
          ((DirichletCharacter.differentiable_completedLFunction hinvNe).continuous
            |>.continuousAt).comp (by fun_prop))
    exact (hpow.mul continuousAt_const).mul hcompleted
  have hLZero : L 0 = 0 := by
    change ZMod.LFunction chi 0 = 0
    rw [ZMod.LFunction_apply_zero_of_even heven.to_fun, chi.map_zero' hqne,
      neg_zero, zero_div]
  have hratio : Tendsto (fun s => A s / (s * Gammaℝ s))
      (nhdsWithin 0 {0}ᶜ) (nhds (A 0 / 2)) :=
    (hAContinuous.tendsto.mono_left nhdsWithin_le_nhds).div
      Gammaℝ_residue_zero two_ne_zero
  have hslope : Tendsto
      (fun t : ℂ => t⁻¹ • (L (0 + t) - L 0))
      (nhdsWithin 0 {0}ᶜ) (nhds (A 0 / 2)) := by
    apply hratio.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htZero : t ≠ 0 := by simpa using ht
    have hcompleted :
        DirichletCharacter.completedLFunction chi t = A t := by
      have hfun := hchi.completedLFunction_one_sub (1 - t)
      rw [show 1 - (1 - t) = t by ring] at hfun
      simpa only [A] using hfun
    rw [zero_add, hLZero, sub_zero, smul_eq_mul]
    change A t / (t * Gammaℝ t) = t⁻¹ * L t
    rw [show L t = DirichletCharacter.LFunction chi t by rfl,
      DirichletCharacter.LFunction_eq_completed_div_gammaFactor
        chi t (.inr hqne), heven.gammaFactor_def, hcompleted]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hderiv : HasDerivAt L (A 0 / 2) 0 :=
    hasDerivAt_iff_tendsto_slope_zero.mpr hslope
  have hLAnalytic : AnalyticAt ℂ L 0 :=
    (DirichletCharacter.differentiable_LFunction hchiNe).analyticAt 0
  have horder : analyticOrderAt L 0 = 1 :=
    hLAnalytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hLZero (by
      rw [hderiv.deriv]
      exact div_ne_zero hAZero two_ne_zero)
  change (analyticOrderAt L 0).toNat = 1
  rw [horder]
  rfl

noncomputable local instance primitiveShallowCandidateDecidable
    (p : Prop) : Decidable p :=
  Classical.propDecidable p

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] PrimeGap186.primitiveShallowCandidateDecidable

noncomputable def dirichletExplicitFormulaShallowCandidateSingularitiesFinset
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x T : ℝ) : Finset ℂ :=
  dirichletExplicitFormulaCandidateSingularitiesFinset chi
    ((-(1 / 2 : ℝ) : ℂ) - |T| * Complex.I)
    (((1 + 1 / Real.log x : ℝ) : ℂ) + |T| * Complex.I)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] PrimeGap186.primitiveShallowCandidateDecidable
attribute [local instance] inducingEulerProductConductorNeZero

theorem
    mem_dirichletExplicitFormulaShallowCandidateSingularitiesFinset_iff_of_isPrimitive
    {q : ℕ} [NeZero q] {chi : DirichletCharacter ℂ q}
    (hchi : chi.IsPrimitive) {x T : ℝ} (hx : 1 < x) {rho : ℂ} :
    rho ∈ dirichletExplicitFormulaShallowCandidateSingularitiesFinset
        chi x T ↔
      (chi = 1 ∧ rho = 1) ∨
        ((DirichletCharacter.LFunction (chi) (rho) = 0 ∧
            0 < (rho).re ∧ (rho).re < 1) ∧
          |rho.im| ≤ |T|) ∨
        (rho = 0 ∧ chi ≠ 1 ∧ chi.Even) := by
  classical
  rw [dirichletExplicitFormulaShallowCandidateSingularitiesFinset,
    mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff,
    mem_dirichletExplicitFormulaCandidateSingularities_iff]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hright : 1 < 1 + 1 / Real.log x := by
    linarith [one_div_pos.mpr hlog]
  have hright' : 1 < 1 + (Real.log x)⁻¹ := by
    simpa [one_div] using hright
  have hedges : -(1 / 2 : ℝ) < 1 + 1 / Real.log x := by
    linarith
  have hedges' : -(1 / 2 : ℝ) ≤ 1 + (Real.log x)⁻¹ := by
    simpa [one_div] using hedges.le
  constructor
  · rintro ⟨hrect, hpole | hzero⟩
    · exact .inl hpole
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hrect
    norm_num at hrect
    rw [uIcc_of_le hedges'] at hrect
    have hheight : |rho.im| ≤ |T| := abs_le.mpr hrect.2
    by_cases hre : 0 < rho.re
    · have hreOne : rho.re < 1 := by
        by_contra hnot
        have hone : 1 ≤ rho.re := le_of_not_gt hnot
        have hguard : chi ≠ 1 ∨ rho ≠ 1 := hzero.1.symm
        exact (chi.LFunction_ne_zero_of_one_le_re hguard hone) hzero.2
      exact .inr (.inl ⟨⟨hzero.2, hre, hreOne⟩, hheight⟩)
    · have hreNonpos : rho.re ≤ 0 := le_of_not_gt hre
      have hleft : -(1 / 2 : ℝ) < rho.re := by
        rcases hrect.1.1.lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hboundary :=
            (LFunction_ne_zero_on_dirichletExplicitFormulaVerticalEdges
              chi x hx 0 rho.im).1
          apply hboundary
          have hrhoEq :
              (((-((0 : ℕ) : ℝ) - 1 / 2 : ℝ) : ℂ) +
                rho.im * I) = rho := by
            apply Complex.ext
            · simpa using heq
            · simp
          rw [hrhoEq]
          exact hzero.2
      exact .inr (.inr
        ((primitive_LFunction_eq_zero_iff_origin_of_neg_half_lt_re_of_re_nonpos
          chi hchi hleft hreNonpos).mp hzero.2))
  · intro hrhs
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    norm_num
    rw [uIcc_of_le hedges']
    rcases hrhs with hpole | hnontriv | horigin
    · rcases hpole with ⟨rfl, rfl⟩
      exact ⟨⟨⟨by norm_num, hright'.le⟩, by simp⟩, .inl ⟨rfl, rfl⟩⟩
    · rcases hnontriv with ⟨⟨hzero, hre0, hre1⟩, hheight⟩
      have hrhoOne : rho ≠ 1 := by
        intro hrho
        have hre := congrArg Complex.re hrho
        norm_num at hre
        linarith
      exact ⟨⟨⟨by linarith, by linarith⟩, abs_le.mp hheight⟩,
        .inr ⟨.inl hrhoOne, hzero⟩⟩
    · rcases horigin with ⟨rfl, hchiNe, heven⟩
      have hzero :=
        (primitive_LFunction_eq_zero_iff_origin_of_neg_half_lt_re_of_re_nonpos
          chi hchi (by norm_num) (by norm_num)).mpr
            ⟨rfl, hchiNe, heven⟩
      exact ⟨⟨⟨by norm_num, by
        simpa using (show (0 : ℝ) ≤ 1 by norm_num).trans hright'.le⟩, by simp⟩,
        .inr ⟨.inr hchiNe, hzero⟩⟩

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
attribute [local instance] PrimeGap186.primitiveShallowCandidateDecidable

theorem
    dirichletExplicitFormulaShallowCandidateSingularitiesFinset_eq_of_isPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
    dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x T =
      ((if chi = 1 then {1} else ∅) ∪
        dirichletNontrivialLFunctionZerosFinset chi T) ∪
      (if chi ≠ 1 ∧ chi.Even then {0} else ∅) := by
  classical
  ext rho
  rw [mem_dirichletExplicitFormulaShallowCandidateSingularitiesFinset_iff_of_isPrimitive
    hchi hx]
  simp only [Finset.mem_union,
    mem_dirichletNontrivialLFunctionZerosFinset_iff]
  by_cases hchiOne : chi = 1
  · subst chi
    simp
  · by_cases heven : chi.Even
    · simp [hchiOne, heven, and_comm]
    · simp [hchiOne, heven]

theorem sum_nontrivial_candidateContribution_eq_neg_kernelSum
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (x T : ℝ) :
    (∑ rho ∈ dirichletNontrivialLFunctionZerosFinset chi T,
      dirichletExplicitFormulaCandidateContribution chi x rho) =
        -dirichletNontrivialZeroKernelSum chi x T := by
  classical
  rw [dirichletNontrivialZeroKernelSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro rho hrho
  have hzero :=
    (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
  have hrhoOne : rho ≠ 1 := by
    intro hrho
    have hre := congrArg Complex.re hrho
    norm_num at hre
    linarith [hzero.2.2]
  simp [dirichletExplicitFormulaCandidateContribution, hrhoOne,
    dirichletExplicitFormulaZeroResidue]

theorem
    sum_dirichletExplicitFormulaShallowCandidateContribution_eq_of_isPrimitive
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (hchi : chi.IsPrimitive) (x T : ℝ) (hx : 1 < x) :
    (∑ rho ∈
        dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x T,
      dirichletExplicitFormulaCandidateContribution chi x rho) =
      (if chi = 1 then (x : ℂ) - 1 else 0) -
        dirichletNontrivialZeroKernelSum chi x T -
          (if chi ≠ 1 ∧ chi.Even then (Real.log x : ℂ) else 0) := by
  classical
  rw [dirichletExplicitFormulaShallowCandidateSingularitiesFinset_eq_of_isPrimitive
    chi hchi x T hx]
  by_cases hchiOne : chi = 1
  · subst chi
    have horigin : ¬((1 : DirichletCharacter ℂ q) ≠ 1 ∧
        (1 : DirichletCharacter ℂ q).Even) := fun h => h.1 rfl
    have hdisjoint : Disjoint ({1} : Finset ℂ)
        (dirichletNontrivialLFunctionZerosFinset
          (1 : DirichletCharacter ℂ q) T) := by
      rw [Finset.disjoint_left]
      intro rho hrhoOne hrho
      simp only [Finset.mem_singleton] at hrhoOne
      subst rho
      have hzero :=
        (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
      norm_num at hzero
    simp only [ite_true, if_neg horigin, Finset.union_empty]
    rw [Finset.sum_union hdisjoint,
      sum_nontrivial_candidateContribution_eq_neg_kernelSum]
    rw [Finset.sum_singleton,
      dirichletExplicitFormulaCandidateContribution,
      if_pos ⟨rfl, rfl⟩,
      dirichletExplicitFormulaPrincipalPoleResidue_eq_sub_one
        (x := x) (zero_lt_one.trans hx)]
    ring
  · by_cases heven : chi.Even
    · have hq : 1 < q := by
        have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
        have hqne : q ≠ 1 := fun hq => hchiOne (chi.level_one' hq)
        omega
      have hdisjoint : Disjoint
          (dirichletNontrivialLFunctionZerosFinset chi T)
          ({0} : Finset ℂ) := by
        rw [Finset.disjoint_left]
        intro rho hrho hrhoZero
        simp only [Finset.mem_singleton] at hrhoZero
        subst rho
        have hzero :=
          (mem_dirichletNontrivialLFunctionZerosFinset_iff.mp hrho).1
        norm_num at hzero
      have horigin : chi ≠ 1 ∧ chi.Even := ⟨hchiOne, heven⟩
      simp only [if_neg hchiOne, if_pos horigin, Finset.empty_union]
      rw [Finset.sum_union hdisjoint,
        sum_nontrivial_candidateContribution_eq_neg_kernelSum]
      rw [Finset.sum_singleton,
        dirichletExplicitFormulaCandidateContribution,
        if_neg (by simp [hchiOne]),
        dirichletExplicitFormulaZeroResidue_zero,
        analyticOrderNatAt_LFunction_zero_eq_one_of_isPrimitive_even
          hq chi hchi heven]
      norm_num
      ring
    · have horigin : ¬(chi ≠ 1 ∧ chi.Even) := fun h => heven h.2
      simp only [if_neg hchiOne, if_neg horigin, Finset.empty_union,
        Finset.union_empty]
      simpa using
        (sum_nontrivial_candidateContribution_eq_neg_kernelSum chi x T)

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set

theorem
    differentiableAt_dirichletExplicitFormulaIntegrand_of_mem_rectangle_of_not_candidate
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) {z w s : ℂ} (hsRect : s ∈ Complex.Rectangle z w)
    (hsNot :
      s ∉ ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
             (((chi) = 1 ∧ pntCandidate = 1) ∨
               ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                 DirichletCharacter.LFunction (chi) pntCandidate = 0))})) :
    DifferentiableAt ℂ (dirichletExplicitFormulaIntegrand chi x) s := by
  by_cases hchi : chi = 1
  · subst chi
    have hsOne : s ≠ 1 := by
      intro hs
      apply hsNot
      exact
        mem_dirichletExplicitFormulaCandidateSingularities_iff.mpr
          ⟨hsRect, Or.inl ⟨rfl, hs⟩⟩
    have hsL : DirichletCharacter.LFunction
        (1 : DirichletCharacter ℂ N) s ≠ 0 := by
      intro hsZero
      apply hsNot
      exact
        mem_dirichletExplicitFormulaCandidateSingularities_iff.mpr
          ⟨hsRect, Or.inr ⟨Or.inl hsOne, hsZero⟩⟩
    exact
      differentiableAt_dirichletExplicitFormulaIntegrand_one_of_ne_one_of_ne_zero
        x hsOne hsL
  · have hsL : DirichletCharacter.LFunction chi s ≠ 0 := by
      intro hsZero
      apply hsNot
      exact
        mem_dirichletExplicitFormulaCandidateSingularities_iff.mpr
          ⟨hsRect, Or.inr ⟨Or.inr hchi, hsZero⟩⟩
    exact
      differentiableAt_dirichletExplicitFormulaIntegrand_of_ne_zero
        hchi x hsL

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Asymptotics Complex Filter Function Set

noncomputable def principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ rho ∈ P, c rho / (s - rho)

noncomputable def fillFiniteRemovable
    (P : Finset ℂ) (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  if s ∈ P then limUnder (𝓝[≠] s) g else g s

theorem isLittleO_sub_self_inv_of_tendsto_mul
    {g : ℂ → ℂ} {rho : ℂ}
    (h : Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
    (fun s => g s - g rho) =o[𝓝[≠] rho] fun s => (s - rho)⁻¹ := by
  apply Asymptotics.isLittleO_of_tendsto
  · intro s hs
    have hs : s = rho := sub_eq_zero.mp (inv_eq_zero.mp hs)
    simp [hs]
  · have hfull : Tendsto (fun s : ℂ => s - rho) (𝓝 rho) (𝓝 (rho - rho)) :=
      (continuousAt_id.sub continuousAt_const).tendsto
    have hz : Tendsto (fun s : ℂ => s - rho) (𝓝[≠] rho) (𝓝 0) := by
      simpa using hfull.mono_left nhdsWithin_le_nhds
    convert h.sub (hz.mul_const (g rho)) using 1
    · ext s
      simp only [div_eq_mul_inv, inv_inv]
      ring
    · simp

theorem differentiableOn_update_limUnder_of_tendsto_mul
    {g : ℂ → ℂ} {U : Set ℂ} {rho : ℂ} (hrho : U ∈ 𝓝 rho)
    (hd : DifferentiableOn ℂ g (U \ {rho}))
    (h : Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
    DifferentiableOn ℂ
      (update g rho (limUnder (𝓝[≠] rho) g)) U :=
  Complex.differentiableOn_update_limUnder_of_isLittleO hrho hd
    (isLittleO_sub_self_inv_of_tendsto_mul h)

theorem differentiableOn_fillFiniteRemovable_of_tendsto_mul
    (P : Finset ℂ) (g : ℂ → ℂ) (U : Set ℂ)
    (hP : ∀ rho ∈ P, rho ∈ interior U)
    (hd : ∀ s ∈ U, s ∉ P → DifferentiableAt ℂ g s)
    (hrem : ∀ rho ∈ P,
      Tendsto (fun s => (s - rho) * g s) (𝓝[≠] rho) (𝓝 0)) :
    DifferentiableOn ℂ (fillFiniteRemovable P g) U := by
  classical
  intro rho hrhoU
  by_cases hrhoP : rho ∈ P
  · let V : Set ℂ :=
      interior U ∩ ((P.erase rho : Finset ℂ) : Set ℂ)ᶜ
    have hEraseNhd : ((P.erase rho : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 rho :=
      (P.erase rho).finite_toSet.isClosed.compl_mem_nhds (by simp)
    have hV : V ∈ 𝓝 rho :=
      inter_mem (isOpen_interior.mem_nhds (hP rho hrhoP)) hEraseNhd
    have hdV : DifferentiableOn ℂ g (V \ {rho}) := by
      intro s hs
      apply (hd s (interior_subset hs.1.1) ?_).differentiableWithinAt
      intro hsP
      have hsrho : s ≠ rho := by simpa using hs.2
      exact hs.1.2 (by simpa [Finset.mem_erase, hsrho] using hsP)
    have hUpdate : DifferentiableAt ℂ
        (update g rho (limUnder (𝓝[≠] rho) g)) rho :=
      (differentiableOn_update_limUnder_of_tendsto_mul
        hV hdV (hrem rho hrhoP)).differentiableAt hV
    have heq : fillFiniteRemovable P g =ᶠ[𝓝 rho]
        update g rho (limUnder (𝓝[≠] rho) g) := by
      filter_upwards [hEraseNhd] with s hs
      by_cases hsrho : s = rho
      · subst s
        simp [fillFiniteRemovable, hrhoP]
      · have hsNotP : s ∉ P := by
          intro hsP
          exact hs (by simpa [Finset.mem_erase, hsrho] using hsP)
        simp [fillFiniteRemovable, hsNotP, Function.update_of_ne hsrho]
    exact (hUpdate.congr_of_eventuallyEq heq).differentiableWithinAt
  · have hPcompl : ((P : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 rho :=
      P.finite_toSet.isClosed.compl_mem_nhds (by simpa)
    have heq : fillFiniteRemovable P g =ᶠ[𝓝 rho] g := by
      filter_upwards [hPcompl] with s hs
      simp [fillFiniteRemovable, show s ∉ P by simpa using hs]
    exact ((hd rho hrhoU hrhoP).congr_of_eventuallyEq heq).differentiableWithinAt

theorem tendsto_mul_principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) {rho : ℂ} (hrho : rho ∈ P) :
    Tendsto (fun s => (s - rho) * principalPartSum P c s)
      (𝓝[≠] rho) (𝓝 (c rho)) := by
  classical
  have hzero : Tendsto (fun s : ℂ => s - rho) (𝓝[≠] rho) (𝓝 0) := by
    have hfull : Tendsto (fun s : ℂ => s - rho) (𝓝 rho) (𝓝 (rho - rho)) :=
      (continuousAt_id.sub
        (continuousAt_const : ContinuousAt (fun _ : ℂ => rho) rho)).tendsto
    simpa using hfull.mono_left nhdsWithin_le_nhds
  have hother : Tendsto
      (fun s => ∑ q ∈ P.erase rho, c q / (s - q)) (𝓝[≠] rho)
      (𝓝 (∑ q ∈ P.erase rho, c q / (rho - q))) := by
    apply tendsto_finsetSum
    intro q hq
    have hrhoq : rho - q ≠ 0 :=
      sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    exact ((continuousAt_const.div
      (continuousAt_id.sub continuousAt_const) hrhoq).tendsto).mono_left
        nhdsWithin_le_nhds
  have hrhoTerm : Tendsto
      (fun s : ℂ => (s - rho) * (c rho / (s - rho)))
      (𝓝[≠] rho) (𝓝 (c rho)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsrho : s - rho ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hsrho]
  have htotal : Tendsto
      (fun s => (s - rho) * (c rho / (s - rho)) +
        (s - rho) * ∑ q ∈ P.erase rho, c q / (s - q))
      (𝓝[≠] rho) (𝓝 (c rho)) := by
    simpa only [add_zero, zero_mul] using hrhoTerm.add (hzero.mul hother)
  apply htotal.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [principalPartSum,
    ← Finset.add_sum_erase P (fun q => c q / (s - q)) hrho, mul_add]

theorem differentiableOn_filledRemainder
    (P : Finset ℂ) (c : ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ)
    (hP : ∀ rho ∈ P, rho ∈ interior U)
    (hd : ∀ s ∈ U, s ∉ P → DifferentiableAt ℂ f s)
    (hres : ∀ rho ∈ P,
      Tendsto (fun s => (s - rho) * f s) (𝓝[≠] rho) (𝓝 (c rho))) :
    DifferentiableOn ℂ
      (fillFiniteRemovable P
        (fun s => f s - principalPartSum P c s)) U := by
  classical
  apply differentiableOn_fillFiniteRemovable_of_tendsto_mul P
      (fun s => f s - principalPartSum P c s) U hP
  · intro s hsU hsP
    apply (hd s hsU hsP).sub
    apply DifferentiableAt.fun_sum
    intro rho hrho
    exact (differentiableAt_const (c rho)).div
      (differentiableAt_id.sub_const rho)
      (sub_ne_zero.mpr fun h => hsP (h ▸ hrho))
  · intro rho hrho
    have hf := hres rho hrho
    have hs := tendsto_mul_principalPartSum P c hrho
    simpa only [mul_sub, sub_self] using hf.sub hs

theorem
    tendsto_sub_mul_dirichletExplicitFormulaIntegrand_eq_candidateContribution
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (rho : ℂ) :
    Tendsto
      (fun s => (s - rho) * dirichletExplicitFormulaIntegrand chi x s)
      (𝓝[≠] rho)
      (𝓝 (dirichletExplicitFormulaCandidateContribution chi x rho)) := by
  by_cases hchi : chi = 1
  · subst chi
    by_cases hrho : rho = 1
    · subst rho
      simpa [dirichletExplicitFormulaCandidateContribution] using
        (tendsto_sub_one_mul_dirichletExplicitFormulaIntegrand_one
          (N := N) x)
    · simpa [dirichletExplicitFormulaCandidateContribution, hrho] using
        (tendsto_sub_mul_dirichletExplicitFormulaIntegrand_one_of_ne_one
          (N := N) x rho hrho)
  · simpa [dirichletExplicitFormulaCandidateContribution, hchi] using
      (tendsto_sub_mul_dirichletExplicitFormulaIntegrand hchi x rho)

theorem
    exists_differentiableOn_dirichletExplicitFormulaIntegrand_sub_candidatePrincipalParts
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (z w : ℂ)
    (hinside :
      ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
         (((chi) = 1 ∧ pntCandidate = 1) ∨
           ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
             DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
        interior (Complex.Rectangle z w)) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Complex.Rectangle z w) ∧
      Set.EqOn F
        (fun s =>
          dirichletExplicitFormulaIntegrand chi x s -
            ∑ rho ∈
              dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
              dirichletExplicitFormulaCandidateContribution chi x rho /
                (s - rho))
        ((dirichletExplicitFormulaCandidateSingularitiesFinset chi z w :
          Set ℂ)ᶜ) := by
  classical
  let P := dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
  let g : ℂ → ℂ := fun s =>
    dirichletExplicitFormulaIntegrand chi x s -
      principalPartSum P
        (dirichletExplicitFormulaCandidateContribution chi x) s
  refine ⟨fillFiniteRemovable P g, ?_, ?_⟩
  · change DifferentiableOn ℂ
      (fillFiniteRemovable P (fun s =>
        dirichletExplicitFormulaIntegrand chi x s -
          principalPartSum P
            (dirichletExplicitFormulaCandidateContribution chi x) s))
      (Complex.Rectangle z w)
    apply differentiableOn_filledRemainder
    · intro rho hrho
      apply hinside
      exact
        mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mp hrho
    · intro s hsRect hsP
      apply
        differentiableAt_dirichletExplicitFormulaIntegrand_of_mem_rectangle_of_not_candidate
          chi x hsRect
      intro hsCandidate
      exact hsP
        (mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mpr
          hsCandidate)
    · intro rho _hrho
      exact
        tendsto_sub_mul_dirichletExplicitFormulaIntegrand_eq_candidateContribution
          chi x rho
  · intro s hs
    have hsP : s ∉ P := by
      change s ∉
        dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
      exact hs
    simp [fillFiniteRemovable, g, principalPartSum, P, hsP]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex intervalIntegral

theorem wedgeIntegral_comp_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w p : ℂ) :
    Complex.wedgeIntegral z w (fun s => f (s - p)) =
      Complex.wedgeIntegral (z - p) (w - p) f := by
  simp_rw [Complex.wedgeIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    intro t _
    apply congrArg f
    apply Complex.ext <;> simp
  · apply congrArg (Complex.I • ·)
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg f
    apply Complex.ext <;> simp

theorem sq_add_sq_ne_zero_right (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  positivity

theorem inv_add_mul_I (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      ((x : ℂ) - I * (y : ℂ)) / (x ^ 2 + y ^ 2 : ℝ) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr 1
  · simp [map_add, map_mul]
    ring
  · simp [Complex.normSq]
    ring

theorem integral_self_div_sq_add_sq {a b y : ℝ} (hy : y ≠ 0) :
    ∫ x in a..b, x / (x ^ 2 + y ^ 2) =
      Real.log (b ^ 2 + y ^ 2) / 2 -
        Real.log (a ^ 2 + y ^ 2) / 2 := by
  let F : ℝ → ℝ := fun x => Real.log (x ^ 2 + y ^ 2) / 2
  have hF : ∀ x : ℝ, HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
    intro x
    have hbase :
        HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    convert! (hbase.log (sq_add_sq_ne_zero_right x hy)).div_const 2 using 1
    field_simp
  have hderiv : deriv F = fun x => x / (x ^ 2 + y ^ 2) :=
    funext fun x => (hF x).deriv
  rw [← hderiv, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hF x).differentiableAt)]
  rw [hderiv]
  exact
    (continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
      (fun x => sq_add_sq_ne_zero_right x hy)).intervalIntegrable _ _

theorem integral_const_div_sq_add_sq {a b y : ℝ} (hy : y ≠ 0) :
    ∫ x in a..b, y / (x ^ 2 + y ^ 2) =
      Real.arctan (b / y) - Real.arctan (a / y) := by
  simpa only [mul_inv_cancel_left₀ hy, ← intervalIntegral.integral_const_mul,
    ← div_eq_mul_inv, add_comm] using
    congrArg (y * ·) (integral_inv_sq_add_sq (a := a) (b := b) hy)

theorem integral_div_add_mul_I {a b y : ℝ} (hy : y ≠ 0) (c : ℂ) :
    ∫ x : ℝ in a..b, c / (x + y * I) =
      c * (Real.log (b ^ 2 + y ^ 2) / 2 -
        Real.log (a ^ 2 + y ^ 2) / 2) -
      c * I * (Real.arctan (b / y) - Real.arctan (a / y)) := by
  have hpoint (x : ℝ) :
      c / (x + y * I) =
        c * (x / (x ^ 2 + y ^ 2) : ℝ) -
          c * I * (y / (x ^ 2 + y ^ 2) : ℝ) := by
    rw [div_eq_mul_inv, inv_add_mul_I]
    push_cast
    ring
  have hdenom : Continuous fun x : ℝ => x ^ 2 + y ^ 2 :=
    continuous_id.pow 2 |>.add continuous_const
  have hxReal : Continuous fun x : ℝ => x / (x ^ 2 + y ^ 2) :=
    continuous_id.div hdenom (fun x => sq_add_sq_ne_zero_right x hy)
  have hyReal : Continuous fun x : ℝ => y / (x ^ 2 + y ^ 2) :=
    continuous_const.div hdenom (fun x => sq_add_sq_ne_zero_right x hy)
  have hx : IntervalIntegrable
      (fun x : ℝ => c * (x / (x ^ 2 + y ^ 2) : ℝ)) volume a b :=
    (continuous_const.mul (continuous_ofReal.comp hxReal)).intervalIntegrable _ _
  have hyi : IntervalIntegrable
      (fun x : ℝ => c * I * (y / (x ^ 2 + y ^ 2) : ℝ)) volume a b :=
    ((continuous_const.mul continuous_const).mul
      (continuous_ofReal.comp hyReal)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (fun x _ => hpoint x),
    intervalIntegral.integral_sub hx hyi]
  simp_rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_self_div_sq_add_sq hy,
    integral_const_div_sq_add_sq hy]
  push_cast
  rfl

theorem I_mul_div_add_mul_I (x y : ℝ) (c : ℂ) :
    I * (c / (x + y * I)) = c / (y + (-x) * I) := by
  have hrotate : (y : ℂ) + -(x : ℂ) * I =
      -I * ((x : ℂ) + (y : ℂ) * I) := by
    apply Complex.ext <;> simp
  change I * (c / ((x : ℂ) + (y : ℂ) * I)) =
    c / ((y : ℂ) + -(x : ℂ) * I)
  rw [hrotate]
  simp [div_eq_mul_inv]
  ring

theorem I_mul_integral_div_add_mul_I
    {a b x : ℝ} (hx : x ≠ 0) (c : ℂ) :
    I * (∫ y : ℝ in a..b, c / (x + y * I)) =
      c * (Real.log (b ^ 2 + (-x) ^ 2) / 2 -
        Real.log (a ^ 2 + (-x) ^ 2) / 2) -
      c * I * (Real.arctan (b / (-x)) - Real.arctan (a / (-x))) := by
  rw [← intervalIntegral.integral_const_mul]
  calc
    (∫ y : ℝ in a..b, I * (c / (x + y * I))) =
        ∫ y : ℝ in a..b, c / (y + (-x) * I) :=
      intervalIntegral.integral_congr fun y _ => I_mul_div_add_mul_I x y c
    _ = _ := by
      simpa using
        (integral_div_add_mul_I (a := a) (b := b)
          (neg_ne_zero.mpr hx) c)

theorem arctan_div_neg_eq_add_of_div_neg {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x / y < 0) :
    Real.arctan (y / -x) = Real.pi / 2 + Real.arctan (x / y) := by
  have hratio : y / x = (x / y)⁻¹ := by field_simp [hx, hy]
  rw [div_neg, Real.arctan_neg, hratio, Real.arctan_inv_of_neg hxy]
  ring

theorem arctan_div_neg_eq_sub_of_div_pos {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 0 < x / y) :
    Real.arctan (y / -x) = -Real.pi / 2 + Real.arctan (x / y) := by
  have hratio : y / x = (x / y)⁻¹ := by field_simp [hx, hy]
  rw [div_neg, Real.arctan_neg, hratio, Real.arctan_inv_of_pos hxy]
  ring

theorem wedgeIntegral_add_wedgeIntegral_div_of_straddles_zero
    (z w c : ℂ)
    (hzRe : z.re < 0) (hwRe : 0 < w.re)
    (hzIm : z.im < 0) (hwIm : 0 < w.im) :
    Complex.wedgeIntegral z w (fun s => c / s) +
        Complex.wedgeIntegral w z (fun s => c / s) =
      2 * Real.pi * I * c := by
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
  simp only [smul_eq_mul]
  rw [integral_div_add_mul_I hzIm.ne c,
    integral_div_add_mul_I hwIm.ne' c,
    I_mul_integral_div_add_mul_I hwRe.ne' c,
    I_mul_integral_div_add_mul_I hzRe.ne c]
  have h₁ := arctan_div_neg_eq_add_of_div_neg
    hwRe.ne' hzIm.ne (div_neg_of_pos_of_neg hwRe hzIm)
  have h₂ := arctan_div_neg_eq_sub_of_div_pos
    hwRe.ne' hwIm.ne' (div_pos hwRe hwIm)
  have h₃ := arctan_div_neg_eq_sub_of_div_pos
    hzRe.ne hzIm.ne (div_pos_of_neg_of_neg hzRe hzIm)
  have h₄ := arctan_div_neg_eq_add_of_div_neg
    hzRe.ne hwIm.ne' (div_neg_of_neg_of_pos hzRe hwIm)
  rw [h₁, h₂, h₃, h₄]
  push_cast
  ring_nf

theorem wedgeIntegral_add_wedgeIntegral_div_sub_eq_two_pi_I_mul
    (z w p c : ℂ)
    (hzRe : z.re < p.re) (hpRe : p.re < w.re)
    (hzIm : z.im < p.im) (hpIm : p.im < w.im) :
    Complex.wedgeIntegral z w (fun s => c / (s - p)) +
        Complex.wedgeIntegral w z (fun s => c / (s - p)) =
      2 * Real.pi * I * c := by
  rw [wedgeIntegral_comp_sub (fun s => c / s) z w p,
    wedgeIntegral_comp_sub (fun s => c / s) w z p]
  apply wedgeIntegral_add_wedgeIntegral_div_of_straddles_zero
  · simpa using sub_neg.mpr hzRe
  · simpa using sub_pos.mpr hpRe
  · simpa using sub_neg.mpr hzIm
  · simpa using sub_pos.mpr hpIm

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

theorem continuous_horizontal_principal_part
    (c p : ℂ) (y : ℝ) (hy : y ≠ p.im) :
    Continuous (fun x : ℝ => c / ((x : ℂ) + y * I - p)) := by
  refine continuous_const.div (by fun_prop) fun x h => hy ?_
  simpa using congrArg Complex.im (sub_eq_zero.mp h)

theorem continuous_vertical_principal_part
    (c p : ℂ) (x : ℝ) (hx : x ≠ p.re) :
    Continuous (fun y : ℝ => c / ((x : ℂ) + y * I - p)) := by
  refine continuous_const.div (by fun_prop) fun y h => hx ?_
  simpa using congrArg Complex.re (sub_eq_zero.mp h)

theorem
    wedgeIntegral_add_wedgeIntegral_finset_sum_div_sub_eq_two_pi_I_mul_sum
    (z w : ℂ) (P : Finset ℂ) (c : ℂ → ℂ)
    (hP : ∀ p ∈ P,
      z.re < p.re ∧ p.re < w.re ∧ z.im < p.im ∧ p.im < w.im) :
    Complex.wedgeIntegral z w (fun s => ∑ p ∈ P, c p / (s - p)) +
        Complex.wedgeIntegral w z (fun s => ∑ p ∈ P, c p / (s - p)) =
      (2 * Real.pi * I) * ∑ p ∈ P, c p := by
  classical
  have hbottom : ∀ p ∈ P,
      IntervalIntegrable
        (fun x : ℝ => c p / ((x : ℂ) + z.im * I - p)) volume z.re w.re := by
    intro p hp
    exact (continuous_horizontal_principal_part (c p) p z.im
      (ne_of_lt (hP p hp).2.2.1)).intervalIntegrable _ _
  have htop : ∀ p ∈ P,
      IntervalIntegrable
        (fun x : ℝ => c p / ((x : ℂ) + w.im * I - p)) volume w.re z.re := by
    intro p hp
    exact (continuous_horizontal_principal_part (c p) p w.im
      (ne_of_gt (hP p hp).2.2.2)).intervalIntegrable _ _
  have hright : ∀ p ∈ P,
      IntervalIntegrable
        (fun y : ℝ => c p / ((w.re : ℂ) + y * I - p)) volume z.im w.im := by
    intro p hp
    exact (continuous_vertical_principal_part (c p) p w.re
      (ne_of_gt (hP p hp).2.1)).intervalIntegrable _ _
  have hleft : ∀ p ∈ P,
      IntervalIntegrable
        (fun y : ℝ => c p / ((z.re : ℂ) + y * I - p)) volume w.im z.im := by
    intro p hp
    exact (continuous_vertical_principal_part (c p) p z.re
      (ne_of_lt (hP p hp).1)).intervalIntegrable _ _
  have hzw :
      Complex.wedgeIntegral z w (fun s => ∑ p ∈ P, c p / (s - p)) =
        ∑ p ∈ P, Complex.wedgeIntegral z w (fun s => c p / (s - p)) := by
    simp only [Complex.wedgeIntegral]
    rw [intervalIntegral.integral_finsetSum hbottom,
      intervalIntegral.integral_finsetSum hright]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  have hwz :
      Complex.wedgeIntegral w z (fun s => ∑ p ∈ P, c p / (s - p)) =
        ∑ p ∈ P, Complex.wedgeIntegral w z (fun s => c p / (s - p)) := by
    simp only [Complex.wedgeIntegral]
    rw [intervalIntegral.integral_finsetSum htop,
      intervalIntegral.integral_finsetSum hleft]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [hzw, hwz, ← Finset.sum_add_distrib]
  calc
    (∑ p ∈ P, (Complex.wedgeIntegral z w (fun s => c p / (s - p)) +
        Complex.wedgeIntegral w z (fun s => c p / (s - p)))) =
        ∑ p ∈ P, (2 * Real.pi * I) * c p := by
      apply Finset.sum_congr rfl
      intro p hp
      exact wedgeIntegral_add_wedgeIntegral_div_sub_eq_two_pi_I_mul z w p (c p)
        (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 (hP p hp).2.2.2
    _ = (2 * Real.pi * I) * ∑ p ∈ P, c p := by
      rw [Finset.mul_sum]

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex Set
open scoped Interval

theorem intervalIntegrable_horizontal_of_continuousOn_rectangle
    {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F (Complex.Rectangle z w))
    {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + y * I))
      volume z.re w.re := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp
  · exact (Complex.continuous_ofReal.add continuous_const).continuousOn
  · intro t ht
    simpa [Complex.Rectangle, Complex.mem_reProdIm] using And.intro ht hy

theorem intervalIntegrable_vertical_of_continuousOn_rectangle
    {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F (Complex.Rectangle z w))
    {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    IntervalIntegrable (fun t : ℝ => F ((x : ℂ) + t * I))
      volume z.im w.im := by
  apply ContinuousOn.intervalIntegrable
  apply hF.comp
  · exact (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  · intro t ht
    simpa [Complex.Rectangle, Complex.mem_reProdIm] using And.intro hx ht

theorem intervalIntegrable_horizontal_principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) (y a b : ℝ)
    (hy : ∀ p ∈ P, y ≠ p.im) :
    IntervalIntegrable
      (fun t : ℝ => ∑ p ∈ P, c p / ((t : ℂ) + y * I - p))
      volume a b := by
  rw [← Finset.sum_fn]
  apply IntervalIntegrable.sum P
  intro p hp
  exact (continuous_horizontal_principal_part (c p) p y
    (hy p hp)).intervalIntegrable a b

theorem intervalIntegrable_vertical_principalPartSum
    (P : Finset ℂ) (c : ℂ → ℂ) (x a b : ℝ)
    (hx : ∀ p ∈ P, x ≠ p.re) :
    IntervalIntegrable
      (fun t : ℝ => ∑ p ∈ P, c p / ((x : ℂ) + t * I - p))
      volume a b := by
  rw [← Finset.sum_fn]
  apply IntervalIntegrable.sum P
  intro p hp
  exact (continuous_vertical_principal_part (c p) p x
    (hx p hp)).intervalIntegrable a b

theorem
  wedgeIntegral_add_wedgeIntegral_dirichletExplicitFormulaIntegrand_eq_mul_sum_candidateContribution
    {N : ℕ} [NeZero N] (chi : DirichletCharacter ℂ N)
    (x : ℝ) (z w : ℂ)
    (hP : ∀ rho ∈
      dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
        z.re < rho.re ∧ rho.re < w.re ∧
          z.im < rho.im ∧ rho.im < w.im) :
    Complex.wedgeIntegral z w
          (dirichletExplicitFormulaIntegrand chi x) +
        Complex.wedgeIntegral w z
          (dirichletExplicitFormulaIntegrand chi x) =
      (2 * Real.pi * Complex.I) *
        ∑ rho ∈
          dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
          dirichletExplicitFormulaCandidateContribution chi x rho := by
  classical
  let P := dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
  let c : ℂ → ℂ := dirichletExplicitFormulaCandidateContribution chi x
  let f : ℂ → ℂ := dirichletExplicitFormulaIntegrand chi x
  let G : ℂ → ℂ := fun s => ∑ rho ∈ P, c rho / (s - rho)
  change ∀ rho ∈ P,
    z.re < rho.re ∧ rho.re < w.re ∧
      z.im < rho.im ∧ rho.im < w.im at hP
  change Complex.wedgeIntegral z w f + Complex.wedgeIntegral w z f =
    (2 * Real.pi * I) * ∑ rho ∈ P, c rho
  have hinside :
      ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
         (((chi) = 1 ∧ pntCandidate = 1) ∨
           ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
             DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
        interior (Complex.Rectangle z w) := by
    intro rho hrho
    have hrhoP : rho ∈ P := by
      change rho ∈
        dirichletExplicitFormulaCandidateSingularitiesFinset chi z w
      exact mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mpr hrho
    have hrhoPosition := hP rho hrhoP
    have hre : z.re ≤ w.re :=
      (hrhoPosition.1.trans hrhoPosition.2.1).le
    have him : z.im ≤ w.im :=
      (hrhoPosition.2.2.1.trans hrhoPosition.2.2.2).le
    rw [Complex.Rectangle, Complex.interior_reProdIm,
      uIcc_of_le hre, uIcc_of_le him, interior_Icc, interior_Icc,
      Complex.mem_reProdIm]
    exact ⟨⟨hrhoPosition.1, hrhoPosition.2.1⟩,
      ⟨hrhoPosition.2.2.1, hrhoPosition.2.2.2⟩⟩
  obtain ⟨F, hF, hEq⟩ :=
    exists_differentiableOn_dirichletExplicitFormulaIntegrand_sub_candidatePrincipalParts
      chi x z w hinside
  change Set.EqOn F (fun s => f s - G s) ((P : Set ℂ)ᶜ) at hEq
  have hFbottom :
      IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + z.im * I))
        volume z.re w.re :=
    intervalIntegrable_horizontal_of_continuousOn_rectangle
      (y := z.im) hF.continuousOn left_mem_uIcc
  have hFtop :
      IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + w.im * I))
        volume w.re z.re :=
    (intervalIntegrable_horizontal_of_continuousOn_rectangle
      (y := w.im) hF.continuousOn right_mem_uIcc).symm
  have hFright :
      IntervalIntegrable (fun t : ℝ => F ((w.re : ℂ) + t * I))
        volume z.im w.im :=
    intervalIntegrable_vertical_of_continuousOn_rectangle
      (x := w.re) hF.continuousOn right_mem_uIcc
  have hFleft :
      IntervalIntegrable (fun t : ℝ => F ((z.re : ℂ) + t * I))
        volume w.im z.im :=
    (intervalIntegrable_vertical_of_continuousOn_rectangle
      (x := z.re) hF.continuousOn left_mem_uIcc).symm
  have hGbottom :
      IntervalIntegrable (fun t : ℝ => G ((t : ℂ) + z.im * I))
        volume z.re w.re := by
    apply intervalIntegrable_horizontal_principalPartSum P c
    intro rho hrho
    exact ne_of_lt (hP rho hrho).2.2.1
  have hGtop :
      IntervalIntegrable (fun t : ℝ => G ((t : ℂ) + w.im * I))
        volume w.re z.re := by
    apply intervalIntegrable_horizontal_principalPartSum P c
    intro rho hrho
    exact ne_of_gt (hP rho hrho).2.2.2
  have hGright :
      IntervalIntegrable (fun t : ℝ => G ((w.re : ℂ) + t * I))
        volume z.im w.im := by
    apply intervalIntegrable_vertical_principalPartSum P c
    intro rho hrho
    exact ne_of_gt (hP rho hrho).2.1
  have hGleft :
      IntervalIntegrable (fun t : ℝ => G ((z.re : ℂ) + t * I))
        volume w.im z.im := by
    apply intervalIntegrable_vertical_principalPartSum P c
    intro rho hrho
    exact ne_of_lt (hP rho hrho).1
  have hnotBottom (t : ℝ) : ((t : ℂ) + z.im * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).2.2.1
  have hnotTop (t : ℝ) : ((t : ℂ) + w.im * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).2.2.2
  have hnotRight (t : ℝ) : ((w.re : ℂ) + t * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).2.1
  have hnotLeft (t : ℝ) : ((z.re : ℂ) + t * I) ∉ P := by
    intro ht
    simpa using (hP _ ht).1
  have hdecomp {s : ℂ} (hs : s ∉ P) : f s = F s + G s := by
    have hs' : s ∈ ((P : Set ℂ)ᶜ) := hs
    exact eq_add_of_sub_eq (hEq hs').symm
  have hbottom :
      (∫ t : ℝ in z.re..w.re, f ((t : ℂ) + z.im * I)) =
        ∫ t : ℝ in z.re..w.re,
          F ((t : ℂ) + z.im * I) + G ((t : ℂ) + z.im * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotBottom t)
  have htop :
      (∫ t : ℝ in w.re..z.re, f ((t : ℂ) + w.im * I)) =
        ∫ t : ℝ in w.re..z.re,
          F ((t : ℂ) + w.im * I) + G ((t : ℂ) + w.im * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotTop t)
  have hright :
      (∫ t : ℝ in z.im..w.im, f ((w.re : ℂ) + t * I)) =
        ∫ t : ℝ in z.im..w.im,
          F ((w.re : ℂ) + t * I) + G ((w.re : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotRight t)
  have hleft :
      (∫ t : ℝ in w.im..z.im, f ((z.re : ℂ) + t * I)) =
        ∫ t : ℝ in w.im..z.im,
          F ((z.re : ℂ) + t * I) + G ((z.re : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    exact hdecomp (hnotLeft t)
  have hzw : Complex.wedgeIntegral z w f =
      Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G := by
    simp only [Complex.wedgeIntegral]
    rw [hbottom, hright,
      intervalIntegral.integral_add hFbottom hGbottom,
      intervalIntegral.integral_add hFright hGright]
    simp only [smul_add]
    abel
  have hwz : Complex.wedgeIntegral w z f =
      Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G := by
    simp only [Complex.wedgeIntegral]
    rw [htop, hleft,
      intervalIntegral.integral_add hFtop hGtop,
      intervalIntegral.integral_add hFleft hGleft]
    simp only [smul_add]
    abel
  have hFzero :
      Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F = 0 := by
    have hconservative := hF.isConservativeOn z w (fun _ hs => hs)
    rw [hconservative]
    simp
  have hGsum :
      Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G =
        (2 * Real.pi * I) * ∑ rho ∈ P, c rho := by
    simpa [G] using
      wedgeIntegral_add_wedgeIntegral_finset_sum_div_sub_eq_two_pi_I_mul_sum
        z w P c hP
  calc
    Complex.wedgeIntegral z w f + Complex.wedgeIntegral w z f =
        (Complex.wedgeIntegral z w F + Complex.wedgeIntegral z w G) +
          (Complex.wedgeIntegral w z F + Complex.wedgeIntegral w z G) := by
      rw [hzw, hwz]
    _ = (Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F) +
        (Complex.wedgeIntegral z w G + Complex.wedgeIntegral w z G) := by
      abel
    _ = (2 * Real.pi * I) * ∑ rho ∈ P, c rho := by
      rw [hFzero, hGsum, zero_add]

noncomputable def dirichletExplicitFormulaNormalizedRightEdge
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    ∫ t in -U..U,
      dirichletExplicitFormulaIntegrand chi x
        (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)

noncomputable def dirichletExplicitFormulaShallowContourRemainder
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    (x U : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    (I * (∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) - U * I)) -
      I * (∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
          dirichletExplicitFormulaIntegrand chi x
            ((sigma : ℂ) + U * I)) +
      (∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)))

theorem dirichletExplicitFormulaNormalizedRightEdge_eq_sum_add_remainder
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U : ℝ} (hx : 1 < x) (hU : 0 < U)
    (hinside : ({pntCandidate |
      pntCandidate ∈ Complex.Rectangle
        ((((-1 / 2 : ℝ) : ℂ) - U * I))
        ((((1 + 1 / Real.log x : ℝ) : ℂ) + U * I)) ∧
                  (((chi) = 1 ∧ pntCandidate = 1) ∨
                    ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                      DirichletCharacter.LFunction (chi) pntCandidate = 0))}) ⊆
      interior (Complex.Rectangle
        (((-1 / 2 : ℝ) : ℂ) - U * I)
        (((1 + 1 / Real.log x : ℝ) : ℂ) + U * I))) :
    dirichletExplicitFormulaNormalizedRightEdge chi x U =
      (∑ rho ∈
          dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x U,
        dirichletExplicitFormulaCandidateContribution chi x rho) +
      dirichletExplicitFormulaShallowContourRemainder chi x U := by
  classical
  let z : ℂ := ((-1 / 2 : ℝ) : ℂ) - U * I
  let w : ℂ := ((1 + 1 / Real.log x : ℝ) : ℂ) + U * I
  let F : ℂ → ℂ := dirichletExplicitFormulaIntegrand chi x
  let S : ℂ :=
    ∑ rho ∈ dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
      dirichletExplicitFormulaCandidateContribution chi x rho
  let lower : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      F ((sigma : ℂ) - U * I)
  let upper : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      F ((sigma : ℂ) + U * I)
  let right : ℂ :=
    ∫ t in -U..U,
      F (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)
  let left : ℂ :=
    ∫ t in -U..U, F (((-1 / 2 : ℝ) : ℂ) + t * I)
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hinvLog : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog
  have hzwRe : z.re ≤ w.re := by
    dsimp [z, w]
    norm_num
    linarith
  have hzwIm : z.im ≤ w.im := by
    dsimp [z, w]
    norm_num
    linarith
  have hposition : ∀ rho ∈
      dirichletExplicitFormulaCandidateSingularitiesFinset chi z w,
      z.re < rho.re ∧ rho.re < w.re ∧
        z.im < rho.im ∧ rho.im < w.im := by
    intro rho hrho
    have hrhoSet : rho ∈ ({pntCandidate | pntCandidate ∈ Complex.Rectangle (z) (w) ∧
                            (((chi) = 1 ∧ pntCandidate = 1) ∨
                              ((pntCandidate ≠ 1 ∨ (chi) ≠ 1) ∧
                                DirichletCharacter.LFunction (chi) pntCandidate = 0))}) :=
      mem_dirichletExplicitFormulaCandidateSingularitiesFinset_iff.mp hrho
    have hrhoInterior := hinside hrhoSet
    rw [Complex.Rectangle, Complex.interior_reProdIm,
      uIcc_of_le hzwRe, uIcc_of_le hzwIm, interior_Icc, interior_Icc,
      Complex.mem_reProdIm] at hrhoInterior
    exact ⟨hrhoInterior.1.1, hrhoInterior.1.2,
      hrhoInterior.2.1, hrhoInterior.2.2⟩
  have hboundary :=
  wedgeIntegral_add_wedgeIntegral_dirichletExplicitFormulaIntegrand_eq_mul_sum_candidateContribution
      chi x z w hposition
  change Complex.wedgeIntegral z w F + Complex.wedgeIntegral w z F =
    (2 * Real.pi * I) * S at hboundary
  rw [Complex.wedgeIntegral_add_wedgeIntegral_eq] at hboundary
  have hboundary' :
      lower - upper + I * right - I * left =
        (2 * Real.pi * I) * S := by
    simpa [lower, upper, right, left, z, w, ofReal_neg,
      sub_eq_add_neg] using hboundary
  have hIright :
      I * right = (2 * Real.pi * I) * S - lower + upper + I * left := by
    linear_combination hboundary'
  have hmainMul :
      -I * ((2 * Real.pi * I) * S) =
        ((2 * Real.pi : ℝ) : ℂ) * S := by
    calc
      _ = (-I * I) * (((2 * Real.pi : ℝ) : ℂ) * S) := by
        push_cast
        ring
      _ = _ := by rw [neg_mul, I_mul_I]; simp
  have hleftMul : -I * (I * left) = left := by
    rw [← mul_assoc, neg_mul, I_mul_I]
    simp
  have hright :
      right = ((2 * Real.pi : ℝ) : ℂ) * S +
        I * lower - I * upper + left := by
    calc
      _ = -I * (I * right) := by
        rw [← mul_assoc, neg_mul, I_mul_I]
        simp
      _ = -I * ((2 * Real.pi * I) * S - lower + upper + I * left) := by
        rw [hIright]
      _ = _ := by
        rw [mul_add, mul_add, mul_sub]
        rw [hmainMul, hleftMul]
        ring
  have htwoPi : (((2 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast Real.two_pi_pos.ne'
  have hfinset :
      dirichletExplicitFormulaCandidateSingularitiesFinset chi z w =
        dirichletExplicitFormulaShallowCandidateSingularitiesFinset chi x U := by
    simp [z, w, dirichletExplicitFormulaShallowCandidateSingularitiesFinset,
      abs_of_pos hU]
    norm_num
  rw [dirichletExplicitFormulaNormalizedRightEdge,
    dirichletExplicitFormulaShallowContourRemainder]
  change (((2 * Real.pi : ℝ) : ℂ)⁻¹) * right = _
  rw [hright]
  rw [← hfinset]
  change _ = S + (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
    (I * lower - I * upper + left)
  field_simp [htwoPi]
  ring

theorem norm_dirichletExplicitFormulaShallowContourRemainder_le
    {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q)
    {x U A C E : ℝ} (hC : 2 ≤ C) (hE : 0 ≤ E)
    (hlower : ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
        dirichletExplicitFormulaIntegrand chi x
          ((sigma : ℂ) - U * I)‖ ≤ 640 * A * C * E)
    (hupper : ‖∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
        dirichletExplicitFormulaIntegrand chi x
          ((sigma : ℂ) + U * I)‖ ≤ 640 * A * C * E)
    (hleft : ‖∫ t in -U..U,
        dirichletExplicitFormulaIntegrand chi x
          (((-1 / 2 : ℝ) : ℂ) + t * I)‖ ≤ 720 * A * E) :
    ‖dirichletExplicitFormulaShallowContourRemainder chi x U‖ ≤
      1640 * A * C * E := by
  let lower : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) - U * I)
  let upper : ℂ :=
    ∫ sigma in (-1 / 2)..(1 + 1 / Real.log x),
      dirichletExplicitFormulaIntegrand chi x ((sigma : ℂ) + U * I)
  let left : ℂ :=
    ∫ t in -U..U,
      dirichletExplicitFormulaIntegrand chi x
        (((-1 / 2 : ℝ) : ℂ) + t * I)
  change ‖lower‖ ≤ 640 * A * C * E at hlower
  change ‖upper‖ ≤ 640 * A * C * E at hupper
  change ‖left‖ ≤ 720 * A * E at hleft
  have hAE : 0 ≤ A * E := by
    rcases hE.eq_or_lt with hEzero | hEpos
    · rw [← hEzero]
      simp
    · have hnonneg : 0 ≤ 720 * A * E := (norm_nonneg left).trans hleft
      nlinarith
  have htwoAE_le : 2 * (A * E) ≤ C * (A * E) :=
    mul_le_mul_of_nonneg_right hC hAE
  have hinvNorm : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_pi_div_two])
  have hremainderNorm :
      ‖I * lower - I * upper + left‖ ≤
        ‖lower‖ + ‖upper‖ + ‖left‖ := by
    calc
      ‖I * lower - I * upper + left‖ ≤
          ‖I * lower - I * upper‖ + ‖left‖ := norm_add_le _ _
      _ ≤ (‖I * lower‖ + ‖I * upper‖) + ‖left‖ := by
        gcongr
        exact norm_sub_le _ _
      _ = ‖lower‖ + ‖upper‖ + ‖left‖ := by simp
  have hproduct :
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
          ‖I * lower - I * upper + left‖ ≤
        1640 * A * C * E := by
    calc
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ *
        ‖I * lower - I * upper + left‖ ≤
        1 * ‖I * lower - I * upper + left‖ :=
        mul_le_mul_of_nonneg_right hinvNorm (norm_nonneg _)
      _ ≤ ‖lower‖ + ‖upper‖ + ‖left‖ := by
        simpa using hremainderNorm
      _ ≤ (640 * A * C * E) + (640 * A * C * E) + 720 * A * E := by
        gcongr
      _ ≤ 1640 * A * C * E := by
        nlinarith
  simpa [dirichletExplicitFormulaShallowContourRemainder,
    lower, upper, left, norm_mul] using hproduct

end PrimeGap186

namespace PrimeGap186
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
open Complex

noncomputable local instance shallowMainTermCorrectionDecidable
    (p : Prop) : Decidable p :=
  Classical.propDecidable p

end PrimeGap186
