-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Davies.Decay

/-!
# The complete inequality for every finite reference system, and the evolution of reduced states
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a r : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype r] [DecidableEq r]

omit [DecidableEq n] [DecidableEq a] in
lemma dv_trace_submatrix (e : a ≃ n) (A B : Matrix n n ℂ) : (A.submatrix e e * B.submatrix e e).trace = (A * B).trace := by
  rw [submatrix_mul_equiv]
  exact Equiv.sum_comp e fun i => (A * B) i i

lemma dv_matLog_submatrix (e : a ≃ n) (A : Matrix n n ℂ) (hA : A.IsHermitian) : matLog (A.submatrix e e) = (matLog A).submatrix e e :=
  matLog_reindex e.symm A hA

/-- the complete inequality, stated for the reference systems `Fin r`, holds for every finite reference system -/
lemma dv_clsi {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {σ : Matrix n n ℂ} (hσ : IsFullState σ) {α : ℝ} (hC : IsCLSI 𝓛 σ α)
    (ρ : Matrix (n × r) (n × r) ℂ) (hρ : IsFullState ρ) :
    2 * α * relEnt ρ (σ ⊗ₖ traceFst ρ) ≤ entProd (ampl 𝓛) (σ ⊗ₖ traceFst ρ) ρ := by
  let e : n × Fin (Fintype.card r) ≃ n × r := (Equiv.refl n).prodCongr (Fintype.equivFin r).symm
  have h := hC _ (ρ.submatrix e e) (dv_full_submatrix e hρ)
  have h1 : σ ⊗ₖ traceFst (ρ.submatrix e e) = (σ ⊗ₖ traceFst ρ).submatrix e e := rfl
  have h2 : ampl 𝓛 (ρ.submatrix e e) = (ampl 𝓛 ρ).submatrix e e := rfl
  have hτ := (dv_full_kronecker hσ (dv_full_traceFst hρ)).pos.isHermitian
  have h3 : matLog (ρ.submatrix e e) - matLog ((σ ⊗ₖ traceFst ρ).submatrix e e) = (matLog ρ - matLog (σ ⊗ₖ traceFst ρ)).submatrix e e := by
    rw [dv_matLog_submatrix e _ hρ.pos.isHermitian, dv_matLog_submatrix e _ hτ]
    rfl
  rwa [h1, relEnt, entProd, h2, h3, dv_trace_submatrix, dv_trace_submatrix] at h

omit [Fintype a] [DecidableEq a] in
/-- the reduced state of the second system does not move -/
lemma dv_evolution_traceFst {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix (n × a) (n × a) ℂ}
    (hev : IsEvolution (ampl 𝓛) ρ) (t : ℝ) : traceFst (ρ t) = traceFst (ρ 0) := by
  ext x y
  have h : ∀ s, HasDerivAt (fun u => traceFst (ρ u) x y) 0 s := fun s => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) => hev s (i, x) (i, y)
    have h2 : ∑ i, ampl 𝓛 (ρ s) (i, x) (i, y) = 0 := congrFun (congrFun (dv_traceFst_ampl h𝓛 (ρ s)) x) y
    rwa [h2] at h1
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

omit [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [DecidableEq r] in
lemma dv_evolution_dropRef {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ → Matrix (n × r × a) (n × r × a) ℂ} (hev : IsEvolution (ampl 𝓛) ρ) :
    IsEvolution (ampl 𝓛) fun t => dropRef (ρ t) := fun t x y => by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) => hev t (x.1, k, x.2) (y.1, k, y.2)
  rw [← dv_dropRef_ampl]
  exact h

omit [Fintype n] [DecidableEq n] [DecidableEq a] [Fintype r] [DecidableEq r] in
lemma dv_evolution_dropAnc {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : ℝ → Matrix (n × r × a) (n × r × a) ℂ} (hev : IsEvolution (ampl 𝓛) ρ) :
    IsEvolution (ampl 𝓛) fun t => dropAnc (ρ t) := fun t x y => by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) => hev t (x.1, x.2, k) (y.1, y.2, k)
  rw [← dv_dropAnc_ampl]
  exact h

/-- the derivative of the entropy along an evolution -/
lemma dv_hasDerivAt_entropy {𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (h𝓛 : IsGKLS 𝓛) {ρ : ℝ → Matrix n n ℂ} (hev : IsEvolution 𝓛 ρ)
    (h0 : (ρ 0).PosDef) : HasDerivAt (fun t => entropy (ρ t)) (-(𝓛 (ρ 0) * matLog (ρ 0)).trace.re) 0 := by
  have h := (hasDerivAt_trace_mul_log ρ (𝓛 (ρ 0)) (dv_evolution_hermitian h𝓛 hev h0.isHermitian) h0 (hev 0)).fun_neg
  rwa [h𝓛.trace_eq_zero, Complex.zero_re, add_zero] at h

/-- the amplified Hamiltonian part -/
lemma dv_ampl_commutator (H : Matrix n n ℂ) (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (ampl (commutator H + 𝓛) : Matrix (n × a) (n × a) ℂ →ₗ[ℂ] _) = commutator (H ⊗ₖ (1 : Matrix a a ℂ)) + ampl 𝓛 := by
  refine LinearMap.ext fun ρ => ?_
  ext x y
  rw [LinearMap.add_apply, Matrix.add_apply, dv_ampl_apply, dv_ampl_apply, LinearMap.add_apply, Matrix.add_apply, dv_commutator_apply, dv_commutator_apply]
  congr 1
  simp only [Matrix.smul_apply, Matrix.sub_apply, mul_apply, of_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]
  simp

end MemoryThermodynamics
