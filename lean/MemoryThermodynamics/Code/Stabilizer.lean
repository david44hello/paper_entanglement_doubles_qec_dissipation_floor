-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Qubit.Site
public import MemoryThermodynamics.Code.Stabilizer.Pauli
public import MemoryThermodynamics.Code.Stabilizer.Group
public import MemoryThermodynamics.Code.Stabilizer.WeightOne
public import MemoryThermodynamics.Code.Stabilizer.Letters

/-!
# Stabilizer checks: sectors, triggered syndromes, weight one

Only algebra of Pauli strings, no entropy.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

namespace Checks
variable (S : Checks N m)

lemma check_mul_self (a : Fin m) : S.check a * S.check a = 1 := by
  exact S.st_check_mul_self a
lemma check_isHermitian (a : Fin m) : (S.check a).IsHermitian := by
  exact S.st_check_isHermitian a
lemma check_commute (a b : Fin m) : S.check a * S.check b = S.check b * S.check a := by
  exact S.st_check_commute a b

/-- a one-qubit Pauli operator commutes or anticommutes with each check -/
lemma pauliAt_check (i : Fin N) (α : Fin 3) (a : Fin m) :
    pauliAt i α * S.check a = S.check a * pauliAt i α ∨ pauliAt i α * S.check a = -(S.check a * pauliAt i α) := by
  have h : ∀ x : ZMod 2, x.val = 0 ∨ x.val = 1 := by decide
  rw [S.st_pauliAt_check i α a]
  rcases h (S.triggered i α a) with h | h <;> simp [h]

lemma sector_isHermitian (s : Fin m → ZMod 2) : (S.sector s).IsHermitian := by
  exact S.st_sector_isHermitian s
lemma sector_mul_self (s : Fin m → ZMod 2) : S.sector s * S.sector s = S.sector s := by
  exact S.st_sector_mul_self s
lemma sector_mul_of_ne (s t : Fin m → ZMod 2) (h : s ≠ t) : S.sector s * S.sector t = 0 := by
  exact S.st_sector_mul_of_ne s t h
lemma sum_sector : ∑ s, S.sector s = 1 := by
  exact S.st_sum_sector
lemma check_mul_sector (a : Fin m) (s : Fin m → ZMod 2) : S.check a * S.sector s = (-1 : ℂ) ^ (s a).val • S.sector s := by
  exact S.st_check_mul_sector a s

/-- the code projector is the average of the stabilizer group -/
lemma sector_zero_eq : S.sector 0 = ((2 : ℂ) ^ m)⁻¹ • ∑ A : Finset (Fin m), S.elem A := by
  rw [st_sector_eq_sum]
  simp

/-- a one-qubit Pauli operator permutes the sectors -/
theorem pauliAt_sector (i : Fin N) (α : Fin 3) (s : Fin m → ZMod 2) :
    pauliAt i α * S.sector s * pauliAt i α = S.sector (s + S.triggered i α) := by
  exact S.st_pauliAt_sector i α s

/-- the group contains no element of weight one exactly when the code projector kills every one-qubit Pauli operator, for distance two -/
theorem noWeightOne_iff (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) :
    S.NoWeightOne ↔ ∀ i α, S.sector 0 * pauliAt i α * S.sector 0 = 0 := by
  exact S.st_noWeightOne_iff hS hd

end Checks

/-- **Theorem 3.2 (1), stabilizer codes** -/
theorem stabilizer_marginals_aux (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (ρ : Op N) (hρ : IsLogical (S.sector 0) ρ) :
    IsCode (S.sector 0) ∧ ((∀ i, marginal i ρ = (2⁻¹ : ℂ) • 1) ↔ S.NoWeightOne) := by
  refine ⟨S.st_isCode hS, ?_⟩
  rw [S.st_noWeightOne_iff hS hd]
  refine forall_congr' fun i => ?_
  have htr : (marginal i ρ).trace = 1 := by
    rw [← Matrix.one_mul (marginal i ρ), ← trace_siteOp_mul, siteOp_one, Matrix.one_mul, hρ.1.trace_one]
  rw [st_maxMixed_iff _ htr]
  refine forall_congr' fun α => ?_
  obtain ⟨c, hc⟩ := hd i (pauli α.succ)
  rw [← trace_siteOp_mul, st_trace_logical (S.st_sector_mul_self 0) hρ _ c hc, pauliAt, hc, smul_eq_zero, or_iff_left hS]

/-- **Theorem 3.2 (2), every one-qubit Pauli operator triggers a check** -/
theorem anticommuting_check_aux (S : Checks N m) (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (hw : S.NoWeightOne) (i : Fin N) (α : Fin 3) :
    (∃ a, pauliAt i α * S.check a = -(S.check a * pauliAt i α)) ∧ S.triggered i α ≠ 0 := by
  have h := S.st_triggered_ne_zero hS hd hw i α
  refine ⟨?_, h⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x.val = 1 := by decide
  exact ⟨a, by rw [S.st_pauliAt_check i α a, h1 _ ha, pow_one, neg_one_smul]⟩

end MemoryThermodynamics
