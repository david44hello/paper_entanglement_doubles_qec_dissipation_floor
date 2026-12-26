-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic.Spectral

/-!
# Continuity of the functional calculus of Hermitian matrices, entry by entry
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- for a continuous `f` the matrix `f(ρ_i)` tends to `f(ρ₀)` when the Hermitian matrices `ρ_i` tend to `ρ₀` -/
lemma eb_cfc_tendsto (f : ℝ → ℝ) (hf : Continuous f) {ι : Type*} (l : Filter ι) (ρ : ι → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    (hρ : ∀ i, (ρ i).IsHermitian) (hρ₀ : ρ₀.IsHermitian) (h : Filter.Tendsto ρ l (nhds ρ₀)) :
    Filter.Tendsto (fun i => cfc f (ρ i)) l (nhds (cfc f ρ₀)) := by
  let r : ℝ := (‖ρ₀‖ + 1) * ‖(1 : Matrix n n ℂ)‖
  have hsub : ∀ A : Matrix n n ℂ, ‖A‖ ≤ ‖ρ₀‖ + 1 → spectrum ℝ A ⊆ Metric.closedBall (0 : ℝ) r := fun A hA =>
    (spectrum.subset_closedBall_norm_mul A).trans (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
  have hev : ∀ᶠ i in l, ‖ρ i‖ ≤ ‖ρ₀‖ + 1 := (h.norm.eventually_lt_const (lt_add_one _)).mono fun _ hi => hi.le
  exact Filter.Tendsto.cfc (isCompact_closedBall (0 : ℝ) r) f h (hev.mono fun i hi => hsub _ hi)
    (Filter.Eventually.of_forall fun i => (hρ i).isSelfAdjoint) (hsub _ (lt_add_one _).le) hρ₀.isSelfAdjoint hf.continuousOn

/-- the same with the convergence of the entries, for the trace of `f(ρ_i)` -/
lemma eb_trace_cfc_tendsto (f : ℝ → ℝ) (hf : Continuous f) {ι : Type*} (l : Filter ι) (ρ : ι → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    (hρ : ∀ i, (ρ i).IsHermitian) (hρ₀ : ρ₀.IsHermitian) (h : ∀ x y, Filter.Tendsto (fun i => ρ i x y) l (nhds (ρ₀ x y))) :
    Filter.Tendsto (fun i => (cfc f (ρ i)).trace.re) l (nhds (cfc f ρ₀).trace.re) := by
  have h' : Filter.Tendsto ρ l (nhds ρ₀) := tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => h x y
  have hcont : Continuous fun A : Matrix n n ℂ => A.trace.re := Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
  exact (hcont.tendsto _).comp (eb_cfc_tendsto f hf l ρ ρ₀ hρ hρ₀ h')

omit [Fintype n] [DecidableEq n] in
/-- a limit of Hermitian matrices is Hermitian -/
lemma eb_isHermitian_of_tendsto {ι : Type*} (l : Filter ι) [l.NeBot] (ρ : ι → Matrix n n ℂ) (ρ₀ : Matrix n n ℂ)
    (hρ : ∀ i, (ρ i).IsHermitian) (h : ∀ x y, Filter.Tendsto (fun i => ρ i x y) l (nhds (ρ₀ x y))) : ρ₀.IsHermitian := by
  ext x y
  rw [conjTranspose_apply]
  refine tendsto_nhds_unique ((h y x).star) ((h x y).congr fun i => ?_)
  exact ((hρ i).apply x y).symm

end MemoryThermodynamics
