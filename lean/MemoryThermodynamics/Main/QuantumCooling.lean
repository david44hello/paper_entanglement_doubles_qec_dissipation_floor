-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Production
public import MemoryThermodynamics.Main.QuantumCooling.Split
public import MemoryThermodynamics.Main.Tracing

/-!
# Theorem 3.5 (1): the quantum recovery with paired reset jumps
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

/-- **Theorem 3.5 (1), the quantum recovery.** For the paired reset jumps with `Γ₊ > 0` and every state of full rank the entropy production is
at least that of the pinched state. That one is the classical one plus the divergences between the logical states of the sectors, each weighted
with a rate and a population. -/
theorem quantum_cooling {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} (M : ResetModel n r) (Γ Δ : ℝ) (hΓ : 0 < Γ) (ρ : Matrix n n ℂ)
    (hρ : IsFullState ρ) :
    IsGKLS (M.recovery Γ Δ) ∧ IsFullState (M.invariant Δ) ∧ M.recovery Γ Δ (M.invariant Δ) = 0 ∧
    entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch ρ) ≤ entProd (M.recovery Γ Δ) (M.invariant Δ) ρ ∧
    entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch ρ) = populationEP Γ Δ (M.popC ρ) (M.popE ρ) +
      ∑ α, (Γ * M.popE ρ α * relEnt (M.logicalE ρ α) (M.logicalC ρ) + Γ * Real.exp (-Δ) * M.popC ρ * relEnt (M.logicalC ρ) (M.logicalE ρ α)) ∧
    (∀ α, 0 ≤ relEnt (M.logicalE ρ α) (M.logicalC ρ) ∧ 0 ≤ relEnt (M.logicalC ρ) (M.logicalE ρ α) ∧
      (relEnt (M.logicalE ρ α) (M.logicalC ρ) = 0 → M.logicalE ρ α = M.logicalC ρ)) ∧
    populationEP Γ Δ (M.popC ρ) (M.popE ρ) ≤ entProd (M.recovery Γ Δ) (M.invariant Δ) ρ := by
  have h1 := qc_pinch_le M Γ Δ hΓ ρ hρ.pos
  have h2 := qc_population_le M Γ Δ hΓ ρ hρ.pos
  exact ⟨qc_isGKLS M Γ Δ hΓ, qc_invariant_full M Δ, qc_recovery_invariant M Γ Δ, h1, qc_split M Γ Δ hΓ ρ hρ.pos, h2.1, h2.2.trans h1⟩

/-- **Theorem 3.5 (1), the excess over the pinched state.** Along the evolution under the recovery alone, for `Γ₊ > 0`, the entropy production in a state of
full rank minus the one of the pinched state is the rate at which the coherence `D(ρ ‖ 𝓟(ρ))` between the sectors decreases. So it is positive
exactly when this rate is positive. -/
theorem coherence_excess {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} (M : ResetModel n r) (Γ Δ : ℝ) (hΓ : 0 < Γ) (ρ : ℝ → Matrix n n ℂ)
    (hev : IsEvolution (M.recovery Γ Δ) ρ) (h0 : IsFullState (ρ 0)) :
    HasDerivAt (fun t => relEnt (ρ t) (M.pinch (ρ t)))
      (-(entProd (M.recovery Γ Δ) (M.invariant Δ) (ρ 0) - entProd (M.recovery Γ Δ) (M.invariant Δ) (M.pinch (ρ 0)))) 0 := by
  have hG := qc_isGKLS M Γ Δ hΓ
  have hH := tr_isHermitian hG hev h0.pos.isHermitian
  have hPH : ∀ t, (M.pinch (ρ t)).IsHermitian := fun t => by
    rw [Matrix.IsHermitian, ResetModel.pinch, conjTranspose_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [conjTranspose_mul, conjTranspose_mul, (M.hermitian s).eq, (hH t).eq, Matrix.mul_assoc]
  have hc : ∀ t s, matLog (M.pinch (ρ t)) * M.Q s = M.Q s * matLog (M.pinch (ρ t)) := fun t s =>
    qc_matLog_intertwine _ _ _ (hPH t) (hPH t) (by rw [(qc_pinch_mul M _ s).1, (qc_pinch_mul M _ s).2])
  have hT : ∀ X B : Matrix n n ℂ, (∀ s, B * M.Q s = M.Q s * B) → (M.pinch X * B).trace = (X * B).trace := fun X B hB => by
    rw [ResetModel.pinch, Finset.sum_mul, trace_sum]
    calc ∑ s, (M.Q s * X * M.Q s * B).trace = ∑ s, (X * B * M.Q s).trace := Finset.sum_congr rfl fun s _ => by
          rw [Matrix.mul_assoc _ (M.Q s) B, ← hB, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qc_idem,
            Matrix.mul_assoc, trace_mul_comm]
      _ = (X * B).trace := by rw [← trace_sum, ← Finset.mul_sum, M.sum, Matrix.mul_one]
  have h1 := tr_hasDerivAt hG hev h0.pos
  have h2 := hasDerivAt_trace_mul_log (fun t => M.pinch (ρ t)) (M.pinch (M.recovery Γ Δ (ρ 0))) hPH (qc_pinch_posDef M _ h0.pos) fun x y => by
    simp only [ResetModel.pinch, Matrix.sum_apply, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun s _ => HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hev 0 k j).const_mul _).mul_const _
  have h3 : (M.pinch (M.recovery Γ Δ (ρ 0))).trace = 0 := by
    have h := hT (M.recovery Γ Δ (ρ 0)) 1 fun s => by rw [Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_one, Matrix.mul_one] at h
    rw [h, hG.trace_eq_zero]
  rw [h3, Complex.zero_re, add_zero, hT _ _ (hc 0)] at h2
  obtain ⟨l, hl, -⟩ := qc_log_invariant M Δ
  have h4 := qc_trace_pinch M Γ Δ (ρ 0) (matLog (M.pinch (ρ 0)) - matLog (M.invariant Δ)) fun s => by
    rw [Matrix.sub_mul, Matrix.mul_sub, (hl s).1, (hl s).2, hc 0 s]
  have e1 : (fun t => relEnt (ρ t) (M.pinch (ρ t))) =
      fun t => (ρ t * matLog (ρ t)).trace.re - (M.pinch (ρ t) * matLog (M.pinch (ρ t))).trace.re := funext fun t => by
    rw [relEnt, Matrix.mul_sub, trace_sub, Complex.sub_re, hT _ _ (hc t)]
  rw [e1]
  refine (h1.sub h2).congr_deriv ?_
  rw [entProd, entProd, h4]
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re]
  ring

end MemoryThermodynamics
