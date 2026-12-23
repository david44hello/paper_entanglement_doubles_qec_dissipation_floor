-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Davies.Trace
public import MemoryThermodynamics.Code.KnillLaflamme.Gram

/-!
# Subadditivity and the Araki–Lieb inequality for states of full rank
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- subadditivity, when both reduced states have full rank -/
lemma dv_subadditive (ω : Matrix (n × a) (n × a) ℂ) (hω : ω.PosSemidef) (h1 : ω.trace = 1) (hn : (traceSnd ω).PosDef) (ha : (traceFst ω).PosDef) :
    entropy ω ≤ entropy (traceSnd ω) + entropy (traceFst ω) := by
  have h := relEnt_nonneg ω (traceSnd ω ⊗ₖ traceFst ω) hω (hn.kronecker ha)
    (by rw [trace_kronecker, dv_trace_traceSnd, dv_trace_traceFst, h1, one_mul])
  rw [dv_relEnt_prod _ hn _ ha, relEnt, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, add_zero, mutualInfo] at h
  linarith

/-- **Araki–Lieb** for a state of full rank, by a purification: `S(ρ_1) ≤ S(ρ_12) + S(ρ_2)` -/
lemma dv_araki_lieb (ρ : Matrix (n × a) (n × a) ℂ) (hρ : IsFullState ρ) : entropy (traceSnd ρ) ≤ entropy ρ + entropy (traceFst ρ) := by
  obtain ⟨M, hM, hMM⟩ := kl_exists_sqrt ρ hρ.pos.posSemidef
  -- the vector of the purification, as a matrix from (second system, copy) to the first system
  let B : Matrix n (a × (n × a)) ℂ := .of fun i x => M (i, x.1) x.2
  have hB : ∀ i x z, B i (x, z) = M (i, x) z := fun _ _ _ => rfl
  have h : ∀ u v, star (M u v) = M v u := fun u v => congrFun (congrFun hM v) u
  have hρM : ∀ u v, ρ u v = ∑ z, M u z * M z v := fun u v => by rw [← hMM, mul_apply]
  have h1 : B * Bᴴ = traceSnd ρ := by
    ext i j
    simp only [traceSnd, of_apply, hρM, mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by rw [hB, hB, h]
  have h2 : traceFst (Bᴴ * B) = ρ := by
    ext x y
    simp only [traceFst, of_apply, hρM, mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun (i : n) (z : a) => star (B i (z, x)) * B i (z, y))]
    exact Finset.sum_congr rfl fun z _ => by rw [hB, hB, h]
  have h3 : traceSnd (Bᴴ * B) = (traceFst ρ)ᵀ := by
    ext x y
    rw [transpose_apply]
    simp only [traceFst, traceSnd, of_apply, hρM, mul_apply, conjTranspose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by rw [hB, hB, h, mul_comm]
  have hF := dv_full_traceFst hρ
  have h := dv_subadditive (Bᴴ * B) (posSemidef_conjTranspose_mul_self B)
    (by rw [Matrix.trace_mul_comm, h1, dv_trace_traceSnd, hρ.trace_one]) (by rw [h3]; exact hF.pos.transpose) (by rw [h2]; exact hρ.pos)
  rw [h2, h3, kl_entropy_transpose _ hF.pos.isHermitian, ← kl_entropy_mul_conjTranspose, h1] at h
  linarith

/-- twice the coherent information is at most the mutual information -/
lemma dv_coherent_le (ρ : Matrix (n × a) (n × a) ℂ) (hρ : IsFullState ρ) : 2 * (entropy (traceSnd ρ) - entropy ρ) ≤ mutualInfo ρ := by
  have h := dv_araki_lieb ρ hρ
  rw [mutualInfo]
  linarith

end MemoryThermodynamics
