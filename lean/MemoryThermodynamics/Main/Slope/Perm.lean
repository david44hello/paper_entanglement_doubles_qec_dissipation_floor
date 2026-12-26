-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Identities
public import MemoryThermodynamics.Code.Stabilizer

/-!
# Pauli operators permute an eigenbasis

The map `perm i α` is an involution, it shifts the syndrome by the triggered syndrome, and the relative entropy of `σ ρ σ` and `ρ` is a sum
over the populations.
-/

public section

open Matrix
open scoped ComplexOrder

namespace MemoryThermodynamics

variable {N m : ℕ} {S : Checks N m} (B : S.EigenBasis)

/-- The columns of `U` are orthonormal. -/
lemma sl_dot (j k : Fin N → Fin 2) : (star fun x => B.U x j) ⬝ᵥ (fun x => B.U x k) = if j = k then 1 else 0 := by
  have h := congrFun (congrFun B.unitary j) k
  rw [Matrix.one_apply] at h
  rw [← h]; rfl

/-- `σ_i^α` twice is the identity on a column. -/
lemma sl_phase_mul (i : Fin N) (α : Fin 3) (j : Fin N → Fin 2) :
    (B.phase i α j * B.phase i α (B.perm i α j)) • (fun x => B.U x (B.perm i α (B.perm i α j))) = fun x => B.U x j := by
  rw [mul_smul, ← B.pauli_map, ← Matrix.mulVec_smul, ← B.pauli_map, Matrix.mulVec_mulVec, pauliAt_mul_self, Matrix.one_mulVec]

/-- The map of the columns is an involution. -/
lemma sl_perm_perm (i : Fin N) (α : Fin 3) (j : Fin N → Fin 2) : B.perm i α (B.perm i α j) = j := by
  by_contra h
  have h1 := sl_dot B j j
  rw [ite_eq_left rfl, ← sl_phase_mul B i α j, dotProduct_smul, sl_phase_mul B i α j, sl_dot, ite_eq_right (Ne.symm h), smul_zero] at h1
  exact zero_ne_one h1

/-- A sum over all columns does not change under the map of the columns. -/
lemma sl_sum_perm {M : Type*} [AddCommMonoid M] (i : Fin N) (α : Fin 3) (f : (Fin N → Fin 2) → M) : ∑ j, f (B.perm i α j) = ∑ j, f j :=
  Equiv.sum_comp (Function.Involutive.toPerm (B.perm i α) (sl_perm_perm B i α)) f

/-- The phases have modulus one. -/
lemma sl_phase_star (i : Fin N) (α : Fin 3) (j : Fin N → Fin 2) : B.phase i α j * star (B.phase i α j) = 1 := by
  have h1 : (star (pauliAt i α *ᵥ fun x => B.U x j)) ⬝ᵥ (pauliAt i α *ᵥ fun x => B.U x j) = 1 := by
    rw [Matrix.star_mulVec, (pauliAt_isHermitian i α).eq, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, pauliAt_mul_self, Matrix.vecMul_one, sl_dot,
      ite_eq_left rfl]
  rw [B.pauli_map, star_smul, smul_dotProduct, dotProduct_smul, sl_dot, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one] at h1
  rw [mul_comm]; exact h1

/-- `σ_i^α` shifts the syndrome of a column by the triggered syndrome. -/
lemma sl_syn_perm (i : Fin N) (α : Fin 3) (j : Fin N → Fin 2) : B.syn (B.perm i α j) = B.syn j + S.triggered i α := by
  by_contra h
  have hph : B.phase i α j ≠ 0 := fun h0 => by simpa [h0] using sl_phase_star B i α j
  have h1 : S.sector (B.syn j + S.triggered i α) *ᵥ (fun x => B.U x (B.perm i α j)) = fun x => B.U x (B.perm i α j) := by
    have h2 : S.sector (B.syn j + S.triggered i α) *ᵥ (pauliAt i α *ᵥ fun x => B.U x j) = pauliAt i α *ᵥ fun x => B.U x j := by
      rw [← S.pauliAt_sector, Matrix.mulVec_mulVec, Matrix.mul_assoc, pauliAt_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec, B.mem_sector]
    rw [B.pauli_map, Matrix.mulVec_smul] at h2
    exact smul_right_injective _ hph h2
  have h3 := sl_dot B (B.perm i α j) (B.perm i α j)
  rw [ite_eq_left rfl, ← B.mem_sector (B.perm i α j), ← h1, Matrix.mulVec_mulVec, S.sector_mul_of_ne _ _ h, Matrix.zero_mulVec, dotProduct_zero] at h3
  exact zero_ne_one h3

/-- `σ_i^α` permutes the populations. -/
lemma sl_pauli_state (i : Fin N) (α : Fin 3) (w : (Fin N → Fin 2) → ℝ) :
    pauliAt i α * B.state w * pauliAt i α = B.state fun j => w (B.perm i α j) := by
  have hc : ∀ x j, (pauliAt i α * B.U) x j = B.phase i α j * B.U x (B.perm i α j) := fun x j => congrFun (B.pauli_map i α j) x
  have h1 : pauliAt i α * B.state w * pauliAt i α = pauliAt i α * B.U * diagonal (fun j => (w j : ℂ)) * (pauliAt i α * B.U)ᴴ := by
    rw [Matrix.conjTranspose_mul, (pauliAt_isHermitian i α).eq, Checks.EigenBasis.state]; simp only [Matrix.mul_assoc]
  rw [h1]
  ext x y
  rw [Checks.EigenBasis.state, Matrix.mul_apply, Matrix.mul_apply, ← sl_sum_perm B i α]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hc, hc, sl_perm_perm,
    star_mul']
  linear_combination (B.U x j * w (B.perm i α j) * star (B.U y j)) * sl_phase_star B i α (B.perm i α j)

/-- A state with positive populations that sum to one has full rank. -/
lemma sl_isFullState (w : (Fin N → Fin 2) → ℝ) (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j = 1) : IsFullState (B.state w) := by
  constructor
  · refine (Matrix.PosDef.diagonal fun j => ?_).mul_mul_conjTranspose_same ?_
    · exact_mod_cast hw j
    · have hu : B.U * B.Uᴴ = 1 := mul_eq_one_comm.mp B.unitary
      exact Function.LeftInverse.injective (g := B.Uᴴ.vecMul) fun v => by simp [Matrix.vecMul_vecMul, hu]
  · rw [Checks.EigenBasis.state, eb_trace_diag B.U B.unitary]; exact_mod_cast hw1

/-- The relative entropy of `σ ρ σ` and `ρ`. -/
lemma sl_relEnt (i : Fin N) (α : Fin 3) (w : (Fin N → Fin 2) → ℝ) :
    relEnt (pauliAt i α * B.state w * pauliAt i α) (B.state w) = ∑ j, w j * (Real.log (w j) - Real.log (w (B.perm i α j))) := by
  rw [sl_pauli_state, relEnt, Checks.EigenBasis.state, Checks.EigenBasis.state, eb_matLog_diag B.U B.unitary, eb_matLog_diag B.U B.unitary,
    Matrix.mul_sub, eb_mul_diag B.U B.unitary, eb_mul_diag B.U B.unitary, Matrix.trace_sub, eb_trace_diag B.U B.unitary, eb_trace_diag B.U B.unitary,
    ← Finset.sum_sub_distrib, Complex.re_sum, ← sl_sum_perm B i α]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sl_perm_perm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re, mul_sub]

end MemoryThermodynamics
