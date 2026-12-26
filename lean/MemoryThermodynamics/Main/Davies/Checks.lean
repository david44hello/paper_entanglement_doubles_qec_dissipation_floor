-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Davies.Decay
public import MemoryThermodynamics.Code.Stabilizer

/-!
# The measurement of a set of checks
-/

public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {N m : ℕ}

/-- the stabilizer Hamiltonian is Hermitian -/
lemma dv_hamiltonian_isHermitian (S : Checks N m) (J : Fin m → ℝ) : (S.hamiltonian J).IsHermitian := by
  rw [Checks.hamiltonian, IsHermitian, conjTranspose_neg, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_smul, (S.check_isHermitian a).eq, Complex.star_def, Complex.conj_ofReal]

/-- the projection onto the outcome `t` of the checks in `A` -/
noncomputable def dv_outcomeProj (S : Checks N m) (A : Finset (Fin m)) (t : A → ZMod 2) : Op N :=
  ∑ s : Fin m → ZMod 2, if ∀ a : A, s a = t a then S.sector s else 0

lemma dv_outcomeProj_isHermitian (S : Checks N m) (A : Finset (Fin m)) (t : A → ZMod 2) : (dv_outcomeProj S A t).IsHermitian := by
  rw [dv_outcomeProj, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  · exact (S.sector_isHermitian s).eq
  · exact conjTranspose_zero

lemma dv_outcomeProj_mul_self (S : Checks N m) (A : Finset (Fin m)) (t : A → ZMod 2) : dv_outcomeProj S A t * dv_outcomeProj S A t = dv_outcomeProj S A t := by
  rw [dv_outcomeProj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single s]
  · split
    · exact S.sector_mul_self s
    · exact Matrix.zero_mul _
  · intro u _ hu
    split
    · split
      · exact S.sector_mul_of_ne s u hu.symm
      · exact Matrix.mul_zero _
    · exact Matrix.zero_mul _
  · simp

lemma dv_sum_outcomeProj (S : Checks N m) (A : Finset (Fin m)) : ∑ t, dv_outcomeProj S A t = 1 := by
  simp only [dv_outcomeProj]
  rw [Finset.sum_comm, ← S.sum_sector]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single fun a : A => s a]
  · simp
  · intro t _ ht
    rw [ite_eq_right]
    exact fun h => ht (funext fun a => (h a).symm)
  · simp

lemma dv_outcomes_eq (S : Checks N m) (ρ : Op N) (A : Finset (Fin m)) (t : A → ZMod 2) : S.outcomes ρ A t = (dv_outcomeProj S A t * ρ).trace.re := by
  rw [dv_outcomeProj, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Checks.outcomes]
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  · rfl
  · simp

/-- the divergence of the outcomes is at most the relative entropy -/
lemma dv_kl_outcomes_le (S : Checks N m) (A : Finset (Fin m)) (ρ τ : Op N) (hρ : ρ.PosDef) (hτ : τ.PosDef) :
    klDivergence (S.outcomes ρ A) (S.outcomes τ A) ≤ relEnt ρ τ := by
  have h := relEnt_measure_le (dv_outcomeProj S A) (dv_outcomeProj_isHermitian S A) (dv_outcomeProj_mul_self S A) (dv_sum_outcomeProj S A) ρ τ hρ hτ
  simpa only [klDivergence, dv_outcomes_eq] using h

end MemoryThermodynamics
