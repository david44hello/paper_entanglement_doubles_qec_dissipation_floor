-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Production.Core

/-!
# Entropy production

The derivative of `Tr ρ ln ρ`, Spohn's inequality, and the loss of mutual information.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- the derivative of `Tr ρ ln ρ` along a curve of Hermitian matrices through a matrix of full rank -/
theorem hasDerivAt_trace_mul_log (ρ : ℝ → Matrix n n ℂ) (X : Matrix n n ℂ) (hρ : ∀ t, (ρ t).IsHermitian) (h0 : (ρ 0).PosDef)
    (hX : ∀ x y, HasDerivAt (fun t => ρ t x y) (X x y) 0) :
    HasDerivAt (fun t => (ρ t * matLog (ρ t)).trace.re) ((X * matLog (ρ 0)).trace.re + X.trace.re) 0 := by
  exact ep_hasDerivAt ρ X hρ h0 hX

/-- a generator in GKLS form annihilates the trace and keeps Hermitian matrices Hermitian -/
theorem IsGKLS.trace_eq_zero {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) (ρ : Matrix n n ℂ) : (𝓛 ρ).trace = 0 := by
  exact ep_gkls_trace h ρ

theorem IsGKLS.conjTranspose {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) (ρ : Matrix n n ℂ) : 𝓛 ρᴴ = (𝓛 ρ)ᴴ := by
  exact ep_gkls_adj h ρ

/-- the evolution exists -/
theorem exists_evolution (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ₀ : Matrix n n ℂ) : ∃ ρ : ℝ → Matrix n n ℂ, IsEvolution 𝓛 ρ ∧ ρ 0 = ρ₀ := by
  exact ep_exists_evolution 𝓛 ρ₀

/-- the evolution is unique -/
theorem IsEvolution.unique {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ τ : ℝ → Matrix n n ℂ} (hρ : IsEvolution 𝓛 ρ) (hτ : IsEvolution 𝓛 τ) (h : ρ 0 = τ 0) :
    ρ = τ := by
  exact ep_unique hρ hτ h

theorem IsGKLS.ampl {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h : IsGKLS 𝓛) : IsGKLS (MemoryThermodynamics.ampl (a := a) 𝓛) := by
  exact ep_ampl_gkls h

/-- **Spohn's inequality** -/
theorem entProd_nonneg (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (ρ : Matrix n n ℂ) (hρ : IsFullState ρ) : 0 ≤ entProd 𝓛 σ ρ := by
  have h := ep_spohn h𝓛 σ ρ hσ.pos hinv hρ.pos
  rw [entProd, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- the entropy production does not grow when the ancilla is traced out -/
theorem entProd_traceSnd_le (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0)
    (τ : Matrix a a ℂ) (hτ : IsFullState τ) (ρ : Matrix (n × a) (n × a) ℂ) (hρ : IsFullState ρ) :
    entProd 𝓛 σ (traceSnd ρ) ≤ entProd (MemoryThermodynamics.ampl 𝓛) (σ ⊗ₖ τ) ρ := by
  have h := ep_core h𝓛 ρ hρ.pos
  rw [entProd, entProd, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, ep_cross (ep_gkls_trace h𝓛) σ τ hσ.pos hτ.pos,
    Complex.sub_re, Complex.sub_re]
  linarith

end MemoryThermodynamics
