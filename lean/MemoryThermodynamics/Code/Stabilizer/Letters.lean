-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Code.Stabilizer.Group

/-!
# The triggered syndrome from the letters of the checks
-/

public section

open Matrix
open scoped ComplexOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-- a one-site Pauli operator goes through a Pauli string with the sign of the letters at that site -/
lemma st_pauliAt_mul_string (i : Fin N) (α : Fin 3) (q : Fin N → Fin 4) (e : ℂ)
    (h : pauli α.succ * pauli (q i) = e • (pauli (q i) * pauli α.succ)) : pauliAt i α * pauliString q = e • (pauliString q * pauliAt i α) := by
  have he : e = ∏ j, Function.update (fun _ : Fin N => (1 : ℂ)) i e j := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const_one, mul_one]
  rw [pauliAt, st_siteOp_eq, pauliString, st_productOp_mul, st_productOp_mul]
  conv_rhs => rw [he, ← st_productOp_smul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, h]
  · simp only [Function.update_of_ne hj, Matrix.one_mul, Matrix.mul_one, one_smul]

namespace Checks
variable (S : Checks N m)

/-- a one-site Pauli operator goes through a check with the sign of the letters at that site -/
lemma st_pauliAt_mul_check (i : Fin N) (α : Fin 3) (a : Fin m) (e : ℂ)
    (h : pauli α.succ * pauli (S.letters a i) = e • (pauli (S.letters a i) * pauli α.succ)) :
    pauliAt i α * S.check a = e • (S.check a * pauliAt i α) := by
  rw [check, Matrix.mul_smul, st_pauliAt_mul_string i α _ e h, Matrix.smul_mul, smul_comm]

/-- a Pauli operator whose letter commutes with the letters of all checks at its site triggers nothing -/
lemma st_triggered_eq_zero_of (i : Fin N) (α : Fin 3)
    (h : ∀ a, pauli α.succ * pauli (S.letters a i) = pauli (S.letters a i) * pauli α.succ) : S.triggered i α = 0 := by
  funext a
  have h1 := S.st_pauliAt_mul_check i α a 1 (by rw [one_smul, h])
  rw [one_smul] at h1
  rw [triggered, ite_eq_left h1, Pi.zero_apply]

/-- a Pauli operator whose letter anticommutes with the letter of a check at its site triggers that check -/
lemma st_triggered_ne_zero_of (i : Fin N) (α : Fin 3) (a : Fin m)
    (h : pauli α.succ * pauli (S.letters a i) = -(pauli (S.letters a i) * pauli α.succ)) : S.triggered i α ≠ 0 := by
  intro h0
  have h1 := S.st_pauliAt_mul_check i α a (-1) (by rw [neg_one_smul, h])
  have h2 := S.st_conj_check i α a
  rw [h1, h0, Pi.zero_apply, ZMod.val_zero, pow_zero, one_smul, Matrix.smul_mul, Matrix.mul_assoc, st_pauliAt_mul_self, Matrix.mul_one,
    neg_one_smul] at h2
  have h4 : S.check a = 0 := by
    ext x y
    have h5 := congrFun (congrFun h2 x) y
    rw [Matrix.neg_apply] at h5
    rw [Matrix.zero_apply]
    linear_combination (-1 / 2 : ℂ) * h5
  have h3 := S.st_check_mul_self a
  rw [h4, Matrix.mul_zero] at h3
  exact zero_ne_one h3

end Checks

end MemoryThermodynamics
