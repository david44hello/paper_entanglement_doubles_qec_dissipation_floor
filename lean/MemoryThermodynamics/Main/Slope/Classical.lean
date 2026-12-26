-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Code.Stabilizer

/-!
# Checks made of `Z` only

Such checks are diagonal with the entries `±1`. `X_i` and `Y_i` flip the bit `i`, and they trigger every check with `Z` at the site `i`.
`Z_i` triggers no check. The computational basis is an eigenbasis.
-/

public section

open Matrix
open scoped ComplexOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-- The diagonal of the letter `1` or `Z`. -/
def sl_dz (c : Fin 4) : Fin 2 → ℂ := if c = 3 then ![1, -1] else 1

/-- The diagonal of a check made of `Z` only. -/
def sl_d (S : Checks N m) (a : Fin m) (x : Fin N → Fin 2) : ℂ := ((S.sign a : ℤ) : ℂ) * ∏ i, sl_dz (S.letters a i) (x i)

/-- The bit string `j` with the bit `i` flipped. -/
def sl_flip (i : Fin N) (j : Fin N → Fin 2) : Fin N → Fin 2 := Function.update j i (j i + 1)

/-- The letters `1` and `Z` are diagonal. -/
lemma sl_pauli_diagonal (c : Fin 4) (hc : c = 0 ∨ c = 3) : pauli c = diagonal (sl_dz c) := by
  rcases hc with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli, sl_dz]

/-- The square of an entry of a letter is one. -/
lemma sl_dz_mul_self (c : Fin 4) (b : Fin 2) : sl_dz c b * sl_dz c b = 1 := by
  unfold sl_dz; split <;> fin_cases b <;> simp

/-- `Z` changes the sign when the bit is flipped. -/
lemma sl_dz_flip (b : Fin 2) : sl_dz 3 (b + 1) = -sl_dz 3 b := by
  fin_cases b <;> simp [sl_dz]

/-- A check made of `Z` only is diagonal. -/
lemma sl_check_diagonal (S : Checks N m) (hz : ∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) (a : Fin m) : S.check a = diagonal (sl_d S a) := by
  have h : (fun i => pauli (S.letters a i)) = fun i => diagonal (sl_dz (S.letters a i)) := funext fun i => sl_pauli_diagonal _ (hz a i)
  rw [Checks.check, pauliString, h, qs_productOp_diagonal, ← diagonal_smul]; rfl

/-- The square of an entry of a check is one. -/
lemma sl_d_mul_self (S : Checks N m) (a : Fin m) (x : Fin N → Fin 2) : sl_d S a x * sl_d S a x = 1 := by
  have h1 : ((S.sign a : ℤ) : ℂ) * ((S.sign a : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (S.sign a) with h | h <;> simp [h]
  rw [sl_d, mul_mul_mul_comm, h1, ← Finset.prod_mul_distrib, one_mul]
  exact Finset.prod_eq_one fun i _ => sl_dz_mul_self _ _

/-- A flip at a site with the letter `Z` changes the sign of the check. -/
lemma sl_d_flip (S : Checks N m) (a : Fin m) (i : Fin N) (h : S.letters a i = 3) (x : Fin N → Fin 2) : sl_d S a (sl_flip i x) = -sl_d S a x := by
  have h1 : ∏ k ∈ Finset.univ.erase i, sl_dz (S.letters a k) (sl_flip i x k) = ∏ k ∈ Finset.univ.erase i, sl_dz (S.letters a k) (x k) :=
    Finset.prod_congr rfl fun k hk => by rw [sl_flip, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [sl_d, sl_d, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h1, ← Finset.mul_prod_erase _ (fun k => sl_dz (S.letters a k) (x k)) (Finset.mem_univ i),
    sl_flip, Function.update_self, h, sl_dz_flip]
  ring

/-- `Z_i` is diagonal. -/
lemma sl_pauliAt_two (i : Fin N) : pauliAt i 2 = diagonal fun x => sl_dz 3 (x i) := by
  rw [pauliAt, show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, sl_pauli_diagonal 3 (Or.inr rfl), qs_siteOp_diagonal]

/-- The entry of a one-qubit Pauli operator between a bit string and its flip. -/
lemma sl_pauliAt_flip (i : Fin N) (α : Fin 3) (x : Fin N → Fin 2) : pauliAt i α x (sl_flip i x) = pauli α.succ (x i) (x i + 1) := by
  have h : ∀ j, j ≠ i → x j = sl_flip i x j := fun j hj => by rw [sl_flip, Function.update_of_ne hj]
  rw [pauliAt, siteOp, Matrix.of_apply, ite_eq_left h, sl_flip, Function.update_self]

/-- `Z_i` triggers no check. -/
lemma sl_triggered_two (S : Checks N m) (hz : ∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) (i : Fin N) : S.triggered i 2 = 0 := by
  funext a
  rw [Checks.triggered, ite_eq_left]; · rfl
  rw [sl_pauliAt_two, sl_check_diagonal S hz, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun x => mul_comm _ _)

/-- `X_i` and `Y_i` trigger a check with the letter `Z` at the site `i`. -/
lemma sl_triggered_ne (S : Checks N m) (hz : ∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) (i : Fin N) (hi : ∃ a, S.letters a i = 3)
    (α : Fin 3) (hα : α ≠ 2) : S.triggered i α ≠ 0 := by
  obtain ⟨a, ha⟩ := hi
  intro h
  have h1 := congrFun h a
  rw [Checks.triggered, Pi.zero_apply] at h1
  have h2 : pauliAt i α * S.check a = S.check a * pauliAt i α := by
    by_contra hne; rw [ite_eq_right hne] at h1; exact one_ne_zero h1
  have h3 := congrFun (congrFun h2 fun _ => 0) (sl_flip i fun _ => 0)
  rw [sl_check_diagonal S hz, Matrix.mul_diagonal, Matrix.diagonal_mul, sl_pauliAt_flip, sl_d_flip S a i ha] at h3
  have hd : sl_d S a (fun _ => 0) ≠ 0 := fun h0 => by simpa [h0] using sl_d_mul_self S a fun _ => 0
  have hp : pauli α.succ 0 (0 + 1) ≠ 0 := by
    fin_cases α
    · simp [pauli]
    · simp [pauli]
    · exact absurd rfl hα
  exact mul_ne_zero hp hd (by linear_combination (-1 / 2 : ℂ) * h3)

/-- A vector that every factor fixes is fixed by the product of a list. -/
lemma sl_list_prod_mulVec (L : List (Op N)) (v : (Fin N → Fin 2) → ℂ) (h : ∀ A ∈ L, A *ᵥ v = v) : L.prod *ᵥ v = v := by
  induction L with
  | nil => rw [List.prod_nil, Matrix.one_mulVec]
  | cons A L ih =>
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih fun A' hA => h A' (List.mem_cons_of_mem _ hA), h A List.mem_cons_self]

open Classical in
/-- The syndrome of a bit string for checks made of `Z` only. -/
noncomputable def sl_syn (S : Checks N m) (j : Fin N → Fin 2) (a : Fin m) : ZMod 2 := if sl_d S a j = 1 then 0 else 1

/-- The sign that belongs to the syndrome is the entry of the check. -/
lemma sl_syn_sign (S : Checks N m) (j : Fin N → Fin 2) (a : Fin m) : (-1 : ℂ) ^ (sl_syn S j a).val * sl_d S a j = 1 := by
  rcases mul_self_eq_one_iff.mp (sl_d_mul_self S a j) with h | h
  · simp [sl_syn, h]
  · have h1 : ¬(-1 : ℂ) = 1 := by norm_num
    simp [sl_syn, h, h1, ZMod.val_one]

/-- A diagonal matrix acts on a basis vector as a number. -/
lemma sl_diagonal_mulVec (d : (Fin N → Fin 2) → ℂ) (j : Fin N → Fin 2) :
    diagonal d *ᵥ (fun x => (1 : Op N) x j) = d j • fun x => (1 : Op N) x j := by
  funext x
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : x = j
  · rw [h]
  · rw [Matrix.one_apply_ne h, mul_zero, mul_zero]

/-- A basis vector lies in the sector of its syndrome. -/
lemma sl_mem_sector (S : Checks N m) (hz : ∀ a i, S.letters a i = 0 ∨ S.letters a i = 3) (j : Fin N → Fin 2) :
    S.sector (sl_syn S j) *ᵥ (fun x => (1 : Op N) x j) = fun x => (1 : Op N) x j := by
  refine sl_list_prod_mulVec _ _ fun A hA => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hA
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sl_check_diagonal S hz, sl_diagonal_mulVec, smul_smul, sl_syn_sign,
    one_smul, ← two_smul ℂ, smul_smul]
  norm_num

/-- `X` and `Y` flip a basis vector, `Z` gives a sign. -/
lemma sl_pauliAt_mulVec (i : Fin N) (α : Fin 3) (j : Fin N → Fin 2) :
    pauliAt i α *ᵥ (fun x => (1 : Op N) x j) =
      pauli α.succ ((if α = 2 then j else sl_flip i j) i) (j i) • fun x => (1 : Op N) x (if α = 2 then j else sl_flip i j) := by
  have h1 : pauliAt i α *ᵥ (fun x => (1 : Op N) x j) = fun x => pauliAt i α x j := by
    funext x; exact congrFun (congrFun (Matrix.mul_one (pauliAt i α)) x) j
  rw [h1]
  funext x
  rw [Pi.smul_apply, smul_eq_mul, pauliAt, siteOp, Matrix.of_apply]
  have hz : ∀ b c : Fin 2, b ≠ (if α = 2 then c else c + 1) → pauli α.succ b c = 0 := by
    fin_cases α <;> intro b c <;> fin_cases b <;> fin_cases c <;> simp [pauli]
  have hi : (if α = 2 then j else sl_flip i j) i = if α = 2 then j i else j i + 1 := by
    split
    · rfl
    · rw [sl_flip, Function.update_self]
  have ho : ∀ k, k ≠ i → (if α = 2 then j else sl_flip i j) k = j k := fun k hk => by
    split
    · rfl
    · rw [sl_flip, Function.update_of_ne hk]
  by_cases hx : x = if α = 2 then j else sl_flip i j
  · rw [← hx, Matrix.one_apply_eq, mul_one, ite_eq_left fun k hk => by rw [hx, ho k hk]]
  · rw [Matrix.one_apply_ne hx, mul_zero]
    split
    · rename_i h
      refine hz _ _ fun hxi => hx (funext fun k => ?_)
      by_cases hk : k = i
      · rw [hk, hi, hxi]
      · rw [ho k hk, h k hk]
    · rfl

end MemoryThermodynamics
