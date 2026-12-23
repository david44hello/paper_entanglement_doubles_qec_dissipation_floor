-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Davies.Trace

/-!
# A GKLS evolution keeps states of full rank for all later times

With `𝓛 ρ = G ρ + ρ G† + Σ L ρ L†` and `W' = -W G`, `W 0 = 1`, the derivative of `X = W ρ W†` is `Σ (W L) ρ (W L)†`. So `X` grows as long as
`ρ` is positive, and `X ≥ X 0 > 0` gives that `ρ` stays positive.
-/

public section

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- the generator in the form `G ρ + ρ G† + Σ L ρ L†` -/
lemma dv_generator_form {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) :
    ∃ (G : Matrix n n ℂ) (m : ℕ) (L : Fin m → Matrix n n ℂ), ∀ ρ, 𝓛 ρ = G * ρ + ρ * Gᴴ + ∑ k, L k * ρ * (L k)ᴴ := by
  obtain ⟨H, m, L, hH, h⟩ := h
  refine ⟨-Complex.I • H - (2⁻¹ : ℂ) • ∑ k, (L k)ᴴ * L k, m, L, fun ρ => ?_⟩
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  have h3 : star (-Complex.I) = Complex.I := by simp
  have h4 : (∑ k, (L k)ᴴ * L k)ᴴ = ∑ k, (L k)ᴴ * L k := by simp [conjTranspose_sum]
  have h5 : ∀ k, dissipator (L k) ρ = L k * ρ * (L k)ᴴ - (2⁻¹ : ℂ) • ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k)) := fun k => by
    simp [dissipator, Matrix.mul_assoc]
  rw [h, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, h2, h3, h4, hH.eq]
  simp only [h5, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  module

omit [DecidableEq n] in
lemma dv_hasDerivAt_mul {A B : ℝ → Matrix n n ℂ} {A' B' : Matrix n n ℂ} {t : ℝ} (hA : ∀ x y, HasDerivAt (fun s => A s x y) (A' x y) t)
    (hB : ∀ x y, HasDerivAt (fun s => B s x y) (B' x y) t) (x y : n) :
    HasDerivAt (fun s => (A s * B s) x y) ((A' * B t + A t * B') x y) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun z (_ : z ∈ Finset.univ) => (hA x z).fun_mul (hB z y)
  simpa only [Matrix.add_apply, mul_apply, ← Finset.sum_add_distrib] using h

omit [Fintype n] [DecidableEq n] in
lemma dv_hasDerivAt_conjTranspose {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ} (hA : ∀ x y, HasDerivAt (fun s => A s x y) (A' x y) t)
    (x y : n) : HasDerivAt (fun s => (A s)ᴴ x y) (A'ᴴ x y) t := (hA y x).star

omit [DecidableEq n] in
/-- the derivative of a quadratic form -/
lemma dv_hasDerivAt_form {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ} (hA : ∀ x y, HasDerivAt (fun s => A s x y) (A' x y) t) (v : n → ℂ) :
    HasDerivAt (fun s => (star v ⬝ᵥ A s *ᵥ v).re) (star v ⬝ᵥ A' *ᵥ v).re t := by
  have h : HasDerivAt (fun s => star v ⬝ᵥ A s *ᵥ v) (star v ⬝ᵥ A' *ᵥ v) t := by
    simp only [dotProduct, mulVec]
    exact HasDerivAt.fun_sum fun x _ => (HasDerivAt.fun_sum fun y _ => (hA x y).mul_const (v y)).const_mul _
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

omit [DecidableEq n] in
/-- a Hermitian matrix with a positive quadratic form is positive definite -/
lemma dv_posDef_of_re {A : Matrix n n ℂ} (hA : A.IsHermitian) (h : ∀ v, v ≠ 0 → 0 < (star v ⬝ᵥ A *ᵥ v).re) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hA fun v hv => ?_
  refine Complex.pos_iff.2 ⟨h v hv, ?_⟩
  exact (hA.im_star_dotProduct_mulVec_self v).symm

omit [DecidableEq n] in
/-- a curve of Hermitian matrices through a matrix of full rank stays positive for a short time -/
lemma dv_eventually_posDef {A : ℝ → Matrix n n ℂ} (hA : ∀ t, (A t).IsHermitian) (hc : ∀ x y, Continuous fun t => A t x y) (t₀ : ℝ)
    (h0 : (A t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (A t).PosDef := by
  have hcont : Continuous fun z : ℝ × (n → ℂ) => (star z.2 ⬝ᵥ A z.1 *ᵥ z.2).re := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun x _ => ?_)
    refine ((continuous_apply x).comp continuous_snd).star.mul (continuous_finsetSum _ fun y _ => ?_)
    exact ((hc x y).comp continuous_fst).mul ((continuous_apply y).comp continuous_snd)
  have h := (isCompact_sphere (0 : n → ℂ) 1).eventually_forall_of_forall_eventually (x₀ := t₀) (P := fun t v => 0 < (star v ⬝ᵥ A t *ᵥ v).re) fun v hv => by
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    exact (Complex.pos_iff.1 (h0.dotProduct_mulVec_pos hv0)).1
  filter_upwards [h] with t ht
  refine dv_posDef_of_re (hA t) fun v hv => ?_
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 := ht ((‖v‖⁻¹ : ℂ) • v) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn.ne'])
  have h2 : (star ((‖v‖⁻¹ : ℂ) • v) ⬝ᵥ A t *ᵥ ((‖v‖⁻¹ : ℂ) • v)).re = ‖v‖⁻¹ * ‖v‖⁻¹ * (star v ⬝ᵥ A t *ᵥ v).re := by
    rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, ← Complex.ofReal_inv]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  rw [h2] at h1
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h1

/-- the evolution of a Hermitian matrix is Hermitian -/
lemma dv_evolution_hermitian {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ)
    (h0 : (ρ 0).IsHermitian) (t : ℝ) : (ρ t).IsHermitian := by
  have h : IsEvolution 𝓛 fun s => (ρ s)ᴴ := fun s x y => by
    have h1 := dv_hasDerivAt_conjTranspose (hev s) x y
    rwa [← h𝓛.conjTranspose] at h1
  exact congrFun (h.unique hev h0) t

/-- **a GKLS evolution keeps the full rank** for all later times -/
theorem dv_evolution_posDef {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ)
    (h0 : (ρ 0).PosDef) (t : ℝ) (ht : 0 ≤ t) : (ρ t).PosDef := by
  have hH := dv_evolution_hermitian h𝓛 hev h0.isHermitian
  obtain ⟨G, m, L, hG⟩ := dv_generator_form h𝓛
  obtain ⟨W, hW, hW0⟩ := exists_evolution (LinearMap.mulRight ℂ (-G)) (1 : Matrix n n ℂ)
  let X : ℝ → Matrix n n ℂ := fun s => W s * ρ s * (W s)ᴴ
  let X' : ℝ → Matrix n n ℂ := fun s => ∑ k, W s * L k * ρ s * (W s * L k)ᴴ
  have hX : ∀ s x y, HasDerivAt (fun u => X u x y) (X' s x y) s := by
    intro s x y
    have h1 := dv_hasDerivAt_mul (dv_hasDerivAt_mul (hW s) (hev s)) (dv_hasDerivAt_conjTranspose (hW s)) x y
    have h2 : (LinearMap.mulRight ℂ (-G) (W s) * ρ s + W s * 𝓛 (ρ s)) * (W s)ᴴ + W s * ρ s * (LinearMap.mulRight ℂ (-G) (W s))ᴴ = X' s := by
      rw [LinearMap.mulRight_apply, hG]
      simp only [X', conjTranspose_mul, conjTranspose_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc]
      abel
    rwa [h2] at h1
  have hXH : ∀ s, (X s).IsHermitian := fun s => isHermitian_mul_mul_conjTranspose _ (hH s)
  have hX0 : X 0 = ρ 0 := by simp [X, hW0]
  let q : (n → ℂ) → ℝ → ℝ := fun v s => (star v ⬝ᵥ X s *ᵥ v).re
  have hq : ∀ v s, HasDerivAt (q v) (star v ⬝ᵥ X' s *ᵥ v).re s := fun v s => dv_hasDerivAt_form (hX s) v
  have hqc : ∀ v, Continuous (q v) := fun v => continuous_iff_continuousAt.2 fun s => (hq v s).continuousAt
  -- `X s ≥ X 0` gives full rank
  have key : ∀ s, (∀ v, q v 0 ≤ q v s) → (ρ s).PosDef := by
    intro s hs
    have h1 : (X s).PosDef := dv_posDef_of_re (hXH s) fun v hv => by
      refine lt_of_lt_of_le ?_ (hs v)
      change 0 < (star v ⬝ᵥ X 0 *ᵥ v).re
      rw [hX0]
      exact (Complex.pos_iff.1 (h0.dotProduct_mulVec_pos hv)).1
    have h2 : IsUnit (W s) := by
      have h3 : IsUnit (W s * (ρ s * (W s)ᴴ)) := by
        rw [← Matrix.mul_assoc]
        exact h1.isUnit
      exact IsUnit.of_mul_eq_one (ρ s * (W s)ᴴ * (W s * (ρ s * (W s)ᴴ))⁻¹) (by
        rw [← Matrix.mul_assoc]
        exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h3))
    exact h2.posDef_star_right_conjugate_iff.1 h1
  have hsub : Set.Icc 0 t ⊆ {s | ∀ v, q v 0 ≤ q v s} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (fun v => le_rfl) ?_
    · refine IsClosed.inter ?_ isClosed_Icc
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (hqc v)
    · rintro s ⟨hs, -⟩ y hy
      have h1 := dv_eventually_posDef hH (fun x z => continuous_iff_continuousAt.2 fun u => (hev u x z).continuousAt) s (key s hs)
      obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
      have hy' : s < y := hy
      refine ⟨min y (s + δ / 2), fun v => (hs v).trans ?_, lt_min hy' (by linarith), min_le_left _ _⟩
      have h3 : MonotoneOn (q v) (Set.Icc s (min y (s + δ / 2))) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (hqc v).continuousOn (fun u _ => (hq v u).hasDerivWithinAt) fun u hu => ?_
        rw [interior_Icc] at hu
        have h4 : (ρ u).PosDef := h2 (by
          rw [Real.dist_eq, abs_lt]
          have := hu.2.trans_le (min_le_right _ _)
          constructor <;> linarith [hu.1])
        have h5 : (X' u).PosSemidef := posSemidef_sum _ fun k _ => h4.posSemidef.mul_mul_conjTranspose_same _
        exact (Complex.nonneg_iff.1 (h5.dotProduct_mulVec_nonneg v)).1
      have h6 : s ≤ min y (s + δ / 2) := le_min hy'.le (by linarith)
      exact h3 (Set.left_mem_Icc.2 h6) (Set.right_mem_Icc.2 h6) h6
  exact key t (hsub ⟨ht, le_rfl⟩)

/-- the trace is constant along the evolution -/
lemma dv_evolution_trace {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ) (t : ℝ) :
    (ρ t).trace = (ρ 0).trace := by
  have h : ∀ s, HasDerivAt (fun u => (ρ u).trace) 0 s := fun s => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun x (_ : x ∈ Finset.univ) => hev s x x
    have h2 : ∑ x, 𝓛 (ρ s) x x = 0 := h𝓛.trace_eq_zero (ρ s)
    rwa [h2] at h1
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

theorem dv_evolution_full {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ)
    (h0 : IsFullState (ρ 0)) (t : ℝ) (ht : 0 ≤ t) : IsFullState (ρ t) :=
  ⟨dv_evolution_posDef h𝓛 hev h0.pos t ht, by rw [dv_evolution_trace h𝓛 hev, h0.trace_one]⟩

omit [Fintype n] [DecidableEq n] in
lemma dv_evolution_shift {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ) (t : ℝ) :
    IsEvolution 𝓛 fun s => ρ (t + s) := fun s x y => (hev (t + s) x y).comp_const_add t s

end MemoryThermodynamics
