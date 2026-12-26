-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Code.Stabilizer.Group

/-!
# Weight one: the code projector between one-site Pauli operators, and the marginals of logical states
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-- a code projector has a trace that is not zero -/
lemma st_trace_ne_zero {P : Op N} (hP : IsCode P) : P.trace ≠ 0 := by
  intro h
  refine hP.ne_zero (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ?_)
  rw [hP.hermitian, hP.idem, h]

/-- a one-qubit matrix with trace one is maximally mixed exactly when the three Pauli expectations vanish -/
lemma st_maxMixed_iff (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.trace = 1) :
    M = (2⁻¹ : ℂ) • 1 ↔ ∀ α : Fin 3, (pauli α.succ * M).trace = 0 := by
  constructor
  · rintro rfl α
    fin_cases α <;> simp [pauli, Matrix.trace, Fin.sum_univ_two]
  · intro h2
    have hx : M 1 0 + M 0 1 = 0 := by simpa [pauli, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h2 0
    have hy : -(Complex.I * M 1 0) + Complex.I * M 0 1 = 0 := by simpa [pauli, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h2 1
    have hz : M 0 0 + -M 1 1 = 0 := by simpa [pauli, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h2 2
    have ht : M 0 0 + M 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using h
    have hI := Complex.I_mul_I
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination (ht + hz) / 2
    · linear_combination (hx - Complex.I * hy + (M 0 1 - M 1 0) * hI) / 2
    · linear_combination (hx + Complex.I * hy - (M 0 1 - M 1 0) * hI) / 2
    · linear_combination (ht - hz) / 2

namespace Checks
variable (S : Checks N m)

/-- the code space of a stabilizer code is a code -/
lemma st_isCode (hS : S.sector 0 ≠ 0) : IsCode (S.sector 0) := ⟨S.st_sector_isHermitian 0, S.st_sector_mul_self 0, hS⟩

/-- the code projector goes through a one-site Pauli operator as the triggered sector -/
lemma st_sector_mul_pauliAt (i : Fin N) (α : Fin 3) : S.sector 0 * pauliAt i α = pauliAt i α * S.sector (S.triggered i α) := by
  have h := S.st_pauliAt_sector i α 0
  rw [zero_add] at h
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, st_pauliAt_mul_self, Matrix.one_mul]

/-- a Pauli operator that triggers a check has no part inside the code space -/
lemma st_sandwich_of_ne (i : Fin N) (α : Fin 3) (h : S.triggered i α ≠ 0) : S.sector 0 * pauliAt i α * S.sector 0 = 0 := by
  rw [st_sector_mul_pauliAt, Matrix.mul_assoc, S.st_sector_mul_of_ne _ _ h, Matrix.mul_zero]

/-- a Pauli operator that triggers no check keeps the code space -/
lemma st_sandwich_of_eq (i : Fin N) (α : Fin 3) (h : S.triggered i α = 0) :
    S.sector 0 * pauliAt i α * S.sector 0 = pauliAt i α * S.sector 0 := by
  rw [st_sector_mul_pauliAt, h, Matrix.mul_assoc, st_sector_mul_self]

/-- if no group element has weight one, then the code projector and every one-site Pauli operator are orthogonal for the trace -/
lemma st_trace_pauliAt_mul_sector (hw : S.NoWeightOne) (i : Fin N) (α : Fin 3) : (pauliAt i α * S.sector 0).trace = 0 := by
  rw [st_sector_eq_sum, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_zero, smul_zero]
  intro A _
  obtain ⟨e, p, he, h⟩ := S.st_elem_eq A
  rw [Matrix.mul_smul, Matrix.trace_smul, h, Matrix.mul_smul, Matrix.trace_smul, st_pauliAt_eq, st_trace_pauliString_mul]
  split_ifs with hp
  · exfalso
    rw [← hp, ← st_pauliAt_eq] at h
    rcases he with rfl | rfl
    · exact (hw A i α).1 (by rw [h, one_smul])
    · exact (hw A i α).2 (by rw [h, neg_one_smul])
  · rw [smul_zero, smul_zero]

/-- the group contains no element of weight one exactly when the code projector kills every one-qubit Pauli operator, for distance two -/
lemma st_noWeightOne_iff (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) :
    S.NoWeightOne ↔ ∀ i α, S.sector 0 * pauliAt i α * S.sector 0 = 0 := by
  constructor
  · intro hw i α
    by_cases h : S.triggered i α = 0
    · obtain ⟨c, hc⟩ := hd i (pauli α.succ)
      change S.sector 0 * pauliAt i α * S.sector 0 = _ at hc
      have h2 := S.st_trace_pauliAt_mul_sector hw i α
      rw [← st_sandwich_of_eq S i α h, hc, Matrix.trace_smul, smul_eq_mul] at h2
      rw [hc, (mul_eq_zero.mp h2).resolve_right (st_trace_ne_zero (S.st_isCode hS)), zero_smul]
    · exact S.st_sandwich_of_ne i α h
  · intro h A i α
    have h1 : S.elem A * S.sector 0 = S.sector 0 := by rw [st_elem_mul_sector]; simp
    constructor
    · intro he
      refine hS ?_
      rw [← h i α, Matrix.mul_assoc, ← he, h1, st_sector_mul_self]
    · intro he
      refine hS ?_
      rw [← neg_eq_zero, ← h i α, Matrix.mul_assoc, ← neg_neg (pauliAt i α), ← he, Matrix.neg_mul, h1, Matrix.mul_neg, st_sector_mul_self]

/-- without group elements of weight one, every one-site Pauli operator triggers a check -/
lemma st_triggered_ne_zero (hS : S.sector 0 ≠ 0) (hd : DistTwo (S.sector 0)) (hw : S.NoWeightOne) (i : Fin N) (α : Fin 3) :
    S.triggered i α ≠ 0 := by
  intro h
  have h2 := (S.st_noWeightOne_iff hS hd).mp hw i α
  rw [st_sandwich_of_eq S i α h] at h2
  refine hS ?_
  rw [← Matrix.one_mul (S.sector 0), ← st_pauliAt_mul_self i α, Matrix.mul_assoc, h2, Matrix.mul_zero]

end Checks

/-- the expectation of a one-site operator in a logical state is its Knill–Laflamme constant -/
lemma st_trace_logical {P ρ : Op N} (hP : P * P = P) (hρ : IsLogical P ρ) (E : Op N) (c : ℂ) (hc : P * E * P = c • P) : (E * ρ).trace = c := by
  have h1 : P * ρ = ρ := by
    conv_lhs => rw [← hρ.2]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, hρ.2]
  calc (E * ρ).trace = (E * (P * ρ * P)).trace := by rw [hρ.2]
    _ = (P * (E * (P * ρ))).trace := by rw [Matrix.trace_mul_comm P]; simp only [Matrix.mul_assoc]
    _ = (P * E * P * ρ).trace := by simp only [Matrix.mul_assoc]
    _ = c := by rw [hc, Matrix.smul_mul, h1, Matrix.trace_smul, hρ.1.trace_one, smul_eq_mul, mul_one]

end MemoryThermodynamics
