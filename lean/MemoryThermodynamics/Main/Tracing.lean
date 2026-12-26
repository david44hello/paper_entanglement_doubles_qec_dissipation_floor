-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Production

/-!
# Theorem 3.1 (1): Spohn's inequality and tracing out the ancilla
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- the evolution keeps a Hermitian matrix Hermitian -/
lemma tr_isHermitian {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ) (h0 : (ρ 0).IsHermitian)
    (t : ℝ) : (ρ t).IsHermitian := by
  have h1 : IsEvolution 𝓛 fun t => (ρ t)ᴴ := fun t x y => by
    rw [h𝓛.conjTranspose]
    exact (hev t y x).star
  exact congrFun (h1.unique hev h0.eq) t

/-- the derivative of `Tr ρ_t ln ρ_t` along the evolution -/
lemma tr_hasDerivAt {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ) (h0 : (ρ 0).PosDef) :
    HasDerivAt (fun t => (ρ t * matLog (ρ t)).trace.re) (𝓛 (ρ 0) * matLog (ρ 0)).trace.re 0 := by
  have h := hasDerivAt_trace_mul_log ρ (𝓛 (ρ 0)) (tr_isHermitian h𝓛 hev h0.isHermitian) h0 fun x y => hev 0 x y
  rwa [h𝓛.trace_eq_zero, Complex.zero_re, add_zero] at h

/-- the derivative of `Tr ρ_t B` for a fixed matrix `B` -/
lemma tr_hasDerivAt_mul {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ) (B : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s => (ρ s * B).trace.re) (𝓛 (ρ t) * B).trace.re t := by
  have h : HasDerivAt (fun s => (ρ s * B).trace) (𝓛 (ρ t) * B).trace t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (hev t x y).mul_const _
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

/-- the reduced state of the first system evolves with the generator itself -/
lemma tr_traceSnd {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ → Matrix (n × a) (n × a) ℂ} (hev : IsEvolution (ampl 𝓛) ρ) :
    IsEvolution 𝓛 fun t => traceSnd (ρ t) := fun t x y => by
  rw [← ep_traceSnd_ampl]
  simp only [traceSnd, Matrix.of_apply]
  exact HasDerivAt.fun_sum fun z _ => hev t (x, z) (y, z)

/-- the reduced state of the second system does not move -/
lemma tr_traceFst {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : ∀ ρ, (𝓛 ρ).trace = 0) {ρ : ℝ → Matrix (n × a) (n × a) ℂ}
    (hev : IsEvolution (ampl 𝓛) ρ) (t : ℝ) : traceFst (ρ t) = traceFst (ρ 0) := by
  ext x y
  have h : ∀ s, HasDerivAt (fun s => traceFst (ρ s) x y) 0 s := fun s => by
    have h1 : HasDerivAt (fun s => traceFst (ρ s) x y) (traceFst (ampl 𝓛 (ρ s)) x y) s := by
      simp only [traceFst, Matrix.of_apply]
      exact HasDerivAt.fun_sum fun z _ => hev s (z, x) (z, y)
    rwa [ep_traceFst_ampl h𝓛] at h1
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

/-- **Spohn's inequality.** For a GKLS generator with an invariant state of full rank and an initial state of full rank, the entropy
production at time zero is not negative, and it is minus the derivative of the relative entropy along the evolution. -/
theorem spohn (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (ρ : ℝ → Matrix n n ℂ) (hev : IsEvolution 𝓛 ρ) (hρ : IsFullState (ρ 0)) :
    0 ≤ entProd 𝓛 σ (ρ 0) ∧ HasDerivAt (fun t => relEnt (ρ t) σ) (-entProd 𝓛 σ (ρ 0)) 0 := by
  refine ⟨entProd_nonneg 𝓛 h𝓛 σ hσ hinv _ hρ, ?_⟩
  have h := (tr_hasDerivAt h𝓛 hev hρ.pos).sub (tr_hasDerivAt_mul hev (matLog σ) 0)
  have e1 : (fun t => relEnt (ρ t) σ) = (fun t => (ρ t * matLog (ρ t)).trace.re) - fun t => (ρ t * matLog σ).trace.re := by
    funext t; rw [relEnt, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; rfl
  have e2 : -entProd 𝓛 σ (ρ 0) = (𝓛 (ρ 0) * matLog (ρ 0)).trace.re - (𝓛 (ρ 0) * matLog σ).trace.re := by
    rw [entProd, neg_neg, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [e1, e2]; exact h

/-- **Theorem 3.1 (1), tracing out the ancilla.** The noise acts on the first system only, the recovery maps `𝓔 k`, each with its own
reference state of full rank, on both. For every joint state of full rank the entropy production of the noise minus that on the reduced state is
minus the derivative of the mutual information under the noise. The recovery enters only through the sum of the trace expressions
`entProd (𝓔 k) (σE k) ρ`. The `𝓔 k` are any linear maps, and the only other assumption is that this sum is not negative in this state. For
GKLS generators with the invariant states `σE k` the sum is the entropy production of the recovery, and `spohn` gives the assumption. -/
theorem ancilla_tracing (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (τ : Matrix a a ℂ) (hτ : IsFullState τ) {κ : Type*} [Fintype κ]
    (𝓔 : κ → Matrix (n × a) (n × a) ℂ →ₗ[ℂ] Matrix (n × a) (n × a) ℂ) (σE : κ → Matrix (n × a) (n × a) ℂ)
    (ρ : Matrix (n × a) (n × a) ℂ) (hρ : IsFullState ρ) (hσE : ∀ k, IsFullState (σE k)) (hE : 0 ≤ ∑ k, entProd (𝓔 k) (σE k) ρ) :
    ampl 𝓛 (σ ⊗ₖ τ) = 0 ∧
    entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ ≤ entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ ∧
    entProd 𝓛 σ (traceSnd ρ) ≤ entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ ∧
    ∀ ρt : ℝ → Matrix (n × a) (n × a) ℂ, IsEvolution (ampl 𝓛) ρt → ρt 0 = ρ →
      HasDerivAt (fun t => mutualInfo (ρt t)) (-(entProd (ampl 𝓛) (σ ⊗ₖ τ) ρ - entProd 𝓛 σ (traceSnd ρ))) 0 := by
  refine ⟨?_, by linarith, entProd_traceSnd_le 𝓛 h𝓛 σ hσ hinv τ hτ ρ hρ, fun ρt hev h0 => ?_⟩
  · rw [ep_ampl_kronecker, hinv, Matrix.zero_kronecker]
  subst h0
  have hne : Nonempty (n × a) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.trace_one
    simp [Matrix.trace] at this
  obtain ⟨⟨i, x⟩⟩ := hne
  have hn : Nonempty n := ⟨i⟩
  have ha : Nonempty a := ⟨x⟩
  have h1 := tr_hasDerivAt (IsGKLS.ampl h𝓛) hev hρ.pos
  have h2 := tr_hasDerivAt h𝓛 (tr_traceSnd hev) (ec_traceSnd_posDef _ hρ.pos)
  have h3 := (h1.sub h2).add_const (entropy (traceFst (ρt 0)))
  have e1 : (fun t => mutualInfo (ρt t)) = fun t => ((fun t => (ρt t * matLog (ρt t)).trace.re) - fun t => (traceSnd (ρt t) * matLog (traceSnd (ρt t))).trace.re) t +
      entropy (traceFst (ρt 0)) := by
    funext t
    rw [mutualInfo, tr_traceFst h𝓛.trace_eq_zero hev t]; simp only [entropy, Pi.sub_apply]; ring
  have e2 : -(entProd (ampl 𝓛) (σ ⊗ₖ τ) (ρt 0) - entProd 𝓛 σ (traceSnd (ρt 0))) =
      (ampl 𝓛 (ρt 0) * matLog (ρt 0)).trace.re - (𝓛 (traceSnd (ρt 0)) * matLog (traceSnd (ρt 0))).trace.re := by
    rw [entProd, entProd, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, ep_cross h𝓛.trace_eq_zero σ τ hσ.pos hτ.pos,
      Complex.sub_re, Complex.sub_re]
    ring
  rw [e1, e2]; exact h3

end MemoryThermodynamics
