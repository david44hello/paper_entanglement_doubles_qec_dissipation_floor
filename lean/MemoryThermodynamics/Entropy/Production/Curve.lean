-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Mixing
public import MemoryThermodynamics.Main.QuantumCooling.Tools

/-!
# The logarithm along a curve of matrices, and the linear evolution

The logarithm is continuous at a matrix of full rank, `Tr ρ ln ρ` is differentiable there, and `dρ/dt = 𝓛(ρ)` has exactly one solution.
-/

public section

open Matrix Filter
open scoped ComplexOrder Topology

namespace MemoryThermodynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Klein's inequality for matrices of any trace -/
lemma ep_klein (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosDef) :
    (A * matLog B).trace.re + A.trace.re - B.trace.re ≤ (A * matLog A).trace.re := by
  have h := qc_klein_twisted A B 1 hA hB
  rw [conjTranspose_one] at h
  simp only [Matrix.mul_one, Matrix.one_mul] at h
  linarith

/-- the functional calculus depends only on the values at the eigenvalues -/
lemma ep_cfc_congr (f g : ℝ → ℝ) (A : Matrix n n ℂ) (hA : A.IsHermitian) (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    cfc f A = cfc g A := by
  obtain ⟨W, hW, e⟩ := eb_exists_diag A hA
  generalize hA.eigenvalues = d at e h
  rw [e, eb_cfc_diag f W hW, eb_cfc_diag g W hW]
  simp only [h]

/-- the trace of a function of a Hermitian matrix -/
lemma ep_trace_cfc (f : ℝ → ℝ) (A : Matrix n n ℂ) (hA : A.IsHermitian) : (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  obtain ⟨W, hW, e⟩ := eb_exists_diag A hA
  generalize hA.eigenvalues = d at e ⊢
  rw [e, eb_cfc_diag f W hW, eb_trace_diag W hW, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- near a matrix of full rank all Hermitian matrices have full rank, and the logarithm is continuous there -/
lemma ep_matLog_tendsto {ι : Type*} (l : Filter ι) (ρ : ι → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) (hρ : ∀ i, (ρ i).IsHermitian) (h0 : ρ₀.PosDef)
    (h : ∀ x y, Tendsto (fun i => ρ i x y) l (𝓝 (ρ₀ x y))) :
    (∀ᶠ i in l, (ρ i).PosDef) ∧ ∀ x y, Tendsto (fun i => matLog (ρ i) x y) l (𝓝 (matLog ρ₀ x y)) := by
  obtain ⟨c, hc, hc2⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ h0.isHermitian.eigenvalues i := by
    rcases isEmpty_or_nonempty n with hn | hn
    · exact ⟨1, one_pos, fun i => (hn.false i).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min h0.isHermitian.eigenvalues
      exact ⟨_, h0.eigenvalues_pos i, hi⟩
  let g : ℝ → ℝ := fun x => max (c - x) 0
  have hg : Continuous g := by fun_prop
  have h1 := eb_trace_cfc_tendsto g hg l ρ ρ₀ hρ h0.isHermitian h
  have hz : ∀ i, g (h0.isHermitian.eigenvalues i) = 0 := fun i => max_eq_right (by linarith [hc2 i])
  rw [ep_trace_cfc g ρ₀ h0.isHermitian, Finset.sum_eq_zero fun i _ => hz i] at h1
  have h2 : ∀ᶠ i in l, ∀ j, c / 2 < (hρ i).eigenvalues j := by
    filter_upwards [h1.eventually_lt_const (half_pos hc)] with i hi j
    rw [ep_trace_cfc g _ (hρ i)] at hi
    have h3 : g ((hρ i).eigenvalues j) ≤ ∑ k, g ((hρ i).eigenvalues k) :=
      Finset.single_le_sum (f := fun k => g ((hρ i).eigenvalues k)) (fun k _ => le_max_right _ _) (Finset.mem_univ j)
    have h4 : c - (hρ i).eigenvalues j ≤ g ((hρ i).eigenvalues j) := le_max_left _ _
    linarith
  let f : ℝ → ℝ := fun x => Real.log (max x (c / 2))
  have hf : Continuous f := Continuous.log (by fun_prop) fun x => (lt_max_of_lt_right (half_pos hc)).ne'
  refine ⟨h2.mono fun i hi => (hρ i).posDef_iff_eigenvalues_pos.2 fun j => (half_pos hc).trans (hi j), fun x y => ?_⟩
  have h5 := eb_cfc_tendsto f hf l ρ ρ₀ hρ h0.isHermitian (tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => h x y)
  have h6 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h5 x) y
  have h7 : cfc f ρ₀ = matLog ρ₀ := ep_cfc_congr f Real.log ρ₀ h0.isHermitian fun i => congrArg Real.log (max_eq_left (by linarith [hc2 i]))
  rw [h7] at h6
  refine h6.congr' (h2.mono fun i hi => ?_)
  have h8 : cfc f (ρ i) = matLog (ρ i) := ep_cfc_congr f Real.log (ρ i) (hρ i) fun j => congrArg Real.log (max_eq_left (hi j).le)
  exact congrFun (congrFun h8 x) y

/-- the trace of a product is continuous -/
lemma ep_trace_tendsto {ι : Type*} (l : Filter ι) (A B : ι → Matrix n n ℂ) (A₀ B₀ : Matrix n n ℂ)
    (hA : ∀ x y, Tendsto (fun i => A i x y) l (𝓝 (A₀ x y))) (hB : ∀ x y, Tendsto (fun i => B i x y) l (𝓝 (B₀ x y))) :
    Tendsto (fun i => (A i * B i).trace.re) l (𝓝 (A₀ * B₀).trace.re) := by
  refine (Complex.continuous_re.tendsto _).comp ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (hA x y).mul (hB y x)

/-- the derivative of `Tr ρ ln ρ` along a curve of Hermitian matrices through a matrix of full rank -/
lemma ep_hasDerivAt (ρ : ℝ → Matrix n n ℂ) (X : Matrix n n ℂ) (hρ : ∀ t, (ρ t).IsHermitian) (h0 : (ρ 0).PosDef)
    (hX : ∀ x y, HasDerivAt (fun t => ρ t x y) (X x y) 0) :
    HasDerivAt (fun t => (ρ t * matLog (ρ t)).trace.re) ((X * matLog (ρ 0)).trace.re + X.trace.re) 0 := by
  have hc0 : ∀ x y, Tendsto (fun t => ρ t x y) (𝓝[≠] 0) (𝓝 (ρ 0 x y)) := fun x y => (hX x y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hpos, hlog⟩ := ep_matLog_tendsto (𝓝[≠] (0 : ℝ)) ρ (ρ 0) hρ h0 hc0
  let M : ℝ → Matrix n n ℂ := fun t => ((t⁻¹ : ℝ) : ℂ) • (ρ t - ρ 0)
  have hM : ∀ x y, Tendsto (fun t => M t x y) (𝓝[≠] 0) (𝓝 (X x y)) := fun x y => by
    refine (hasDerivAt_iff_tendsto_slope_zero.1 (hX x y)).congr fun t => ?_
    rw [zero_add, Complex.real_smul]; rfl
  -- the two bounds of the difference quotient
  let a : ℝ → ℝ := fun t => (M t * (matLog (ρ 0) + 1)).trace.re
  let b : ℝ → ℝ := fun t => (M t * (matLog (ρ t) + 1)).trace.re
  have hv : (X * (matLog (ρ 0) + 1)).trace.re = (X * matLog (ρ 0)).trace.re + X.trace.re := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re]
  have ha : Tendsto a (𝓝[≠] 0) (𝓝 ((X * matLog (ρ 0)).trace.re + X.trace.re)) := by
    rw [← hv]; exact ep_trace_tendsto _ M (fun _ => matLog (ρ 0) + 1) X _ hM fun x y => tendsto_const_nhds
  have hb : Tendsto b (𝓝[≠] 0) (𝓝 ((X * matLog (ρ 0)).trace.re + X.trace.re)) := by
    rw [← hv]; exact ep_trace_tendsto _ M (fun t => matLog (ρ t) + 1) X _ hM fun x y => (hlog x y).add tendsto_const_nhds
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hdiff : Tendsto (fun t => t⁻¹ • ((ρ (0 + t) * matLog (ρ (0 + t))).trace.re - (ρ 0 * matLog (ρ 0)).trace.re) - a t) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hb.sub ha).abs)
    filter_upwards [hpos] with t ht
    have k1 := ep_klein (ρ t) (ρ 0) ht.posSemidef h0
    have k2 := ep_klein (ρ 0) (ρ t) h0.posSemidef ht
    have e : ∀ L : Matrix n n ℂ, (M t * (L + 1)).trace.re = t⁻¹ * ((ρ t * L).trace.re - (ρ 0 * L).trace.re + (ρ t).trace.re - (ρ 0).trace.re) := fun L => by
      simp only [M, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
      ring
    simp only [a, b, e, zero_add, smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  simpa using hdiff.add ha

/-! ### The evolution -/

section Evolution

/-- the generator on the plain space of functions, which carries its usual norm -/
@[expose] noncomputable def epT (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : (n → n → ℂ) →L[ℂ] (n → n → ℂ) :=
  LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ 𝓛 ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)

lemma epT_apply (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : n → n → ℂ) (x y : n) : epT 𝓛 ρ x y = 𝓛 (Matrix.of ρ) x y := rfl

/-- `e^{t𝓛} ρ₀` solves the equation -/
lemma ep_exists_evolution (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) : ∃ ρ : ℝ → Matrix n n ℂ, IsEvolution 𝓛 ρ ∧ ρ 0 = ρ₀ := by
  let r₀ : n → n → ℂ := fun x y => ρ₀ x y
  refine ⟨fun t => Matrix.of (NormedSpace.exp ((t : ℂ) • epT 𝓛) r₀), fun t x y => ?_, ?_⟩
  · let φ : ((n → n → ℂ) →L[ℂ] (n → n → ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj y).comp ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.apply ℂ (n → n → ℂ) r₀))
    exact (φ.hasFDerivAt.comp_hasDerivAt (t : ℂ) (hasDerivAt_exp_smul_const' (epT 𝓛) (t : ℂ))).comp_ofReal
  · have h0 : ((0 : ℝ) : ℂ) • epT 𝓛 = 0 := by ext ρ x y; simp
    change Matrix.of (NormedSpace.exp (((0 : ℝ) : ℂ) • epT 𝓛) r₀) = ρ₀
    rw [h0, NormedSpace.exp_zero]; rfl

/-- there is only one solution -/
lemma ep_unique {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ τ : ℝ → Matrix n n ℂ} (hρ : IsEvolution 𝓛 ρ) (hτ : IsEvolution 𝓛 τ) (h : ρ 0 = τ 0) :
    ρ = τ := by
  have hd : ∀ {σ : ℝ → Matrix n n ℂ}, IsEvolution 𝓛 σ → ∀ t, HasDerivAt (fun s => (fun x y => σ s x y : n → n → ℂ)) (epT 𝓛 fun x y => σ t x y) t :=
    fun hσ t => hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y => hσ t x y
  have h1 := ODE_solution_unique_univ (v := fun _ => epT 𝓛) (s := fun _ => Set.univ) (K := ‖epT 𝓛‖₊) (t₀ := 0)
    (f := fun s => (fun x y => ρ s x y : n → n → ℂ)) (g := fun s => (fun x y => τ s x y : n → n → ℂ)) (fun t => (epT 𝓛).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hd hρ t, Set.mem_univ _⟩) (fun t => ⟨hd hτ t, Set.mem_univ _⟩) (by simp only [h])
  exact funext fun t => Matrix.ext fun x y => congrFun (congrFun (congrFun h1 t) x) y

end Evolution

end MemoryThermodynamics
