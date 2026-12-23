-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Sectors
public import MemoryThermodynamics.Main.Slope.Classical

/-!
# The code `[[4,2,2]]` fulfils the hypotheses of Theorem 3.2 (1) and (2)

A check that the hypotheses on codes can hold together. No main statement uses this module. The checks are `XXXX` and `ZZZZ`. The eigenbasis
consists of the vectors `(|0 j₁ j₂ j₃⟩ ± |1 j₁' j₂' j₃'⟩) / √2`, where a prime flips a bit.
-/

public section

open Matrix
open scoped ComplexOrder

namespace MemoryThermodynamics

lemma ec_anticommute (a b : Fin 2) (h : a ≠ b) :
    pauli (if a = 0 then 1 else 3) * pauli (if b = 0 then 1 else 3) = (-1 : ℂ) • (pauli (if b = 0 then 1 else 3) * pauli (if a = 0 then 1 else 3)) := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · ext s t; fin_cases s <;> fin_cases t <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · ext s t; fin_cases s <;> fin_cases t <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · exact absurd rfl h

/-- The checks `XXXX` and `ZZZZ` of the code `[[4,2,2]]`. -/
@[expose] def code422 : Checks 4 2 where
  letters := fun a _ => if a = 0 then 1 else 3
  sign := fun _ => 1
  commute := fun a b => by
    by_cases h : a = b
    · rw [h]
    · have h4 : ∏ _i : Fin 4, (-1 : ℂ) = 1 := by simp only [Fin.prod_univ_four]; norm_num
      rw [pauliString, pauliString, qs_productOp_mul, qs_productOp_mul, funext fun _ => ec_anticommute a b h,
        st_productOp_smul (fun _ => (-1 : ℂ)) fun _ => pauli (if b = 0 then 1 else 3) * pauli (if a = 0 then 1 else 3), h4, one_smul]

/-! ### The vectors of the eigenbasis, with entries in `ℤ` -/

/-- the entry of the vector `j` at the bit string `x`, times `√2` -/
def ecU (x j : Fin 4 → Fin 2) : ℤ := if ∀ k, k ≠ 0 → x k + x 0 = j k then (if j 0 = 1 ∧ x 0 = 1 then -1 else 1) else 0
/-- the sign of a bit -/
def ecS (b : Fin 2) : ℤ := if b = 1 then -1 else 1
/-- the flip of one bit -/
def ecF (i : Fin 4) (j : Fin 4 → Fin 2) : Fin 4 → Fin 2 := fun k => if k = i then j k + 1 else j k
/-- the vector to which `X_i` maps the vector `j` -/
def ecX (i : Fin 4) (j : Fin 4 → Fin 2) : Fin 4 → Fin 2 := if i = 0 then fun k => if k = 0 then j k else j k + 1 else ecF i j

lemma ecU_dot : ∀ j k, ∑ x, ecU x j * ecU x k = if j = k then 2 else 0 := by decide +kernel
lemma ecU_X : ∀ i j x, ecU (ecF i x) j = ecS (if i = 0 then j 0 else 0) * ecU x (ecX i j) := by decide +kernel
lemma ecU_Z : ∀ i j x, ecS (x i) * ecU x j = ecS (if i = 0 then 0 else j i) * ecU x (ecF 0 j) := by decide +kernel
lemma ecU_XXXX : ∀ j x, ecU (fun i => x i + 1) j = ecS (j 0) * ecU x j := by decide +kernel
lemma ecU_ZZZZ : ∀ j x, (∏ i, ecS (x i)) * ecU x j = ecS (j 1 + j 2 + j 3) * ecU x j := by decide +kernel

/-! ### Pauli operators on vectors -/

lemma ec_mulVec (M : Op 4) (f : (Fin 4 → Fin 2) → Fin 4 → Fin 2) (g : (Fin 4 → Fin 2) → ℂ) (h : ∀ x y, M x y = if y = f x then g x else 0)
    (v : (Fin 4 → Fin 2) → ℂ) (x : Fin 4 → Fin 2) : (M *ᵥ v) x = g x * v (f x) := by
  simp only [Matrix.mulVec, dotProduct, h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma ec_dz (b : Fin 2) : sl_dz 3 b = ((ecS b : ℤ) : ℂ) := by
  have h := congrFun (congrFun (sl_pauli_diagonal 3 (Or.inr rfl)) b) b
  rw [diagonal_apply_eq] at h
  rw [← h]
  fin_cases b <;> simp [pauli, ecS]

lemma ec_X (i : Fin 4) (v : (Fin 4 → Fin 2) → ℂ) (x : Fin 4 → Fin 2) : (pauliAt i 0 *ᵥ v) x = v (ecF i x) := by
  refine (ec_mulVec _ (ecF i) (fun _ => 1) (fun x y => ?_) v x).trans (one_mul _)
  have hb : ∀ b c : Fin 2, pauli (Fin.succ 0) b c = if c = b + 1 then 1 else 0 := fun b c => by fin_cases b <;> fin_cases c <;> simp [pauli]
  rw [pauliAt, siteOp, Matrix.of_apply, hb]
  by_cases h : y = ecF i x
  · subst h
    rw [ite_eq_left fun k hk => by simp [ecF, hk], ite_eq_left (by simp [ecF]), ite_eq_left rfl]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (funext fun k => by by_cases hk : k = i <;> simp [ecF, hk, h2, h1]) h
    · rfl
    · rfl

lemma ec_Z (i : Fin 4) (v : (Fin 4 → Fin 2) → ℂ) (x : Fin 4 → Fin 2) : (pauliAt i 2 *ᵥ v) x = ((ecS (x i) : ℤ) : ℂ) * v x := by
  rw [sl_pauliAt_two, Matrix.mulVec_diagonal, ec_dz]

lemma ec_Y (i : Fin 4) : (pauliAt i 1 : Op 4) = Complex.I • (pauliAt i 0 * pauliAt i 2) := by
  have h : pauli (Fin.succ 1) = Complex.I • (pauli (Fin.succ 0) * pauli (Fin.succ 2)) := by
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    ext s t; fin_cases s <;> fin_cases t <;> simp [pauli, h3, Matrix.mul_apply, Fin.sum_univ_two]
  rw [pauliAt, pauliAt, pauliAt, siteOp_mul, h]
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-! ### The eigenbasis -/

/-- the vector `j` of the eigenbasis -/
noncomputable def ecV (j : Fin 4 → Fin 2) : (Fin 4 → Fin 2) → ℂ := fun x => ((√2)⁻¹ : ℝ) * ((ecU x j : ℤ) : ℂ)

lemma ecV_X (i : Fin 4) (j : Fin 4 → Fin 2) : pauliAt i 0 *ᵥ ecV j = ((ecS (if i = 0 then j 0 else 0) : ℤ) : ℂ) • ecV (ecX i j) := by
  funext x
  rw [ec_X, Pi.smul_apply, smul_eq_mul, ecV, ecV, ecU_X]
  push_cast; ring

lemma ecV_Z (i : Fin 4) (j : Fin 4 → Fin 2) : pauliAt i 2 *ᵥ ecV j = ((ecS (if i = 0 then 0 else j i) : ℤ) : ℂ) • ecV (ecF 0 j) := by
  funext x
  have h := congrArg (fun z : ℤ => (z : ℂ)) (ecU_Z i j x)
  simp only [Int.cast_mul] at h
  rw [ec_Z, Pi.smul_apply, smul_eq_mul, ecV, ecV]
  linear_combination (((√2)⁻¹ : ℝ) : ℂ) * h

/-- the syndrome of the vector `j` -/
def ecSyn (j : Fin 4 → Fin 2) (a : Fin 2) : ZMod 2 := if (if a = 0 then j 0 else j 1 + j 2 + j 3) = 1 then 1 else 0

lemma ecV_check (j : Fin 4 → Fin 2) (a : Fin 2) : code422.check a *ᵥ ecV j = (-1 : ℂ) ^ (ecSyn j a).val • ecV j := by
  have hs : ∀ b : Fin 2, (-1 : ℂ) ^ (if b = 1 then (1 : ZMod 2) else 0).val = ((ecS b : ℤ) : ℂ) := fun b => by
    fin_cases b <;> simp [ecS, ZMod.val_one]
  have hc : code422.check a = pauliString (code422.letters a) := by simp [Checks.check, code422]
  rw [hc, ecSyn, hs]
  funext x
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases ha : a = 0
  · subst ha
    have hb : ∀ b c : Fin 2, pauli 1 b c = if c = b + 1 then 1 else 0 := fun b c => by fin_cases b <;> fin_cases c <;> simp [pauli]
    rw [ec_mulVec _ (fun x i => x i + 1) (fun _ => 1) (fun x y => ?_), one_mul]
    · simp only [ite_true, ecV, ecU_XXXX]; push_cast; ring
    · simp only [pauliString, productOp, Matrix.of_apply, code422, ite_true, hb, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_imp_iff,
        funext_iff]
  · have hl : (fun i => pauli (code422.letters a i)) = fun _ : Fin 4 => diagonal (sl_dz 3) := funext fun i => by
      rw [← sl_pauli_diagonal 3 (Or.inr rfl)]; simp [code422, ha]
    rw [pauliString, hl, qs_productOp_diagonal, Matrix.mulVec_diagonal, ite_eq_right ha]
    have h1 : ∏ i, sl_dz 3 (x i) = ((∏ i, ecS (x i) : ℤ) : ℂ) := by
      rw [Int.cast_prod]
      exact Finset.prod_congr rfl fun i _ => ec_dz _
    have h := congrArg (fun z : ℤ => (z : ℂ)) (ecU_ZZZZ j x)
    simp only [Int.cast_mul] at h
    rw [h1, ecV]
    linear_combination (((√2)⁻¹ : ℝ) : ℂ) * h

lemma ecV_sector (j : Fin 4 → Fin 2) : code422.sector (ecSyn j) *ᵥ ecV j = ecV j := by
  refine sl_list_prod_mulVec _ _ fun A hA => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hA
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ecV_check, smul_smul, st_sign_mul_self, one_smul, ← two_smul ℂ,
    smul_smul]
  norm_num

/-- The eigenbasis of the code `[[4,2,2]]`. -/
noncomputable def code422Basis : code422.EigenBasis where
  U := .of fun x j => ecV j x
  unitary := by
    ext j k
    have h := congrArg (fun z : ℤ => (z : ℂ)) (ecU_dot j k)
    have h2 : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [Int.cast_sum, Int.cast_mul] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, ecV, star_mul', Complex.star_def, Complex.conj_ofReal, map_intCast]
    calc ∑ x, (((√2)⁻¹ : ℝ) : ℂ) * ((ecU x j : ℤ) : ℂ) * ((((√2)⁻¹ : ℝ) : ℂ) * ((ecU x k : ℤ) : ℂ))
        = 2⁻¹ * ∑ x, ((ecU x j : ℤ) : ℂ) * ((ecU x k : ℤ) : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [← h2]; ring
      _ = (1 : Op 4) j k := by
          rw [h, Matrix.one_apply]; split_ifs <;> simp
  syn := ecSyn
  mem_sector := ecV_sector
  perm := fun i α => if α = 0 then ecX i else if α = 1 then fun j => ecX i (ecF 0 j) else ecF 0
  phase := fun i α j => if α = 0 then ((ecS (if i = 0 then j 0 else 0) : ℤ) : ℂ) else if α = 1 then
      Complex.I * ((ecS (if i = 0 then 0 else j i) : ℤ) : ℂ) * ((ecS (if i = 0 then ecF 0 j 0 else 0) : ℤ) : ℂ)
    else ((ecS (if i = 0 then 0 else j i) : ℤ) : ℂ)
  pauli_map := fun i α j => by
    have h1 : pauliAt i 1 *ᵥ ecV j = (Complex.I * ((ecS (if i = 0 then 0 else j i) : ℤ) : ℂ) * ((ecS (if i = 0 then ecF 0 j 0 else 0) : ℤ) : ℂ)) •
        ecV (ecX i (ecF 0 j)) := by
      rw [ec_Y, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ecV_Z, Matrix.mulVec_smul, ecV_X, smul_smul, smul_smul, mul_assoc]
    fin_cases α
    · exact ecV_X i j
    · exact h1
    · exact ecV_Z i j

/-- There is an eigenbasis in the sense of `slope_limit`. -/
theorem code422_eigenBasis : Nonempty code422.EigenBasis := ⟨code422Basis⟩

/-- No sector is empty. -/
lemma ec_sector_ne_zero (j : Fin 4 → Fin 2) : code422.sector (ecSyn j) ≠ 0 := fun h => by
  have h1 := ecV_sector j
  rw [h, Matrix.zero_mulVec] at h1
  have h2 := congrFun (congrFun code422Basis.unitary j) j
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at h2
  refine zero_ne_one (h2.symm.trans ?_).symm
  exact Finset.sum_eq_zero fun x _ => by
    have h3 : code422Basis.U x j = 0 := (congrFun h1 x).symm
    rw [h3, mul_zero]

/-- The code space is not zero. -/
theorem code422_sector_ne_zero : code422.sector 0 ≠ 0 := by
  have h : ecSyn (fun _ => 0) = 0 := by decide
  exact h ▸ ec_sector_ne_zero fun _ => 0

/-- Every one-qubit Pauli operator triggers a check. -/
lemma ec_triggered (i : Fin 4) (α : Fin 3) : code422.triggered i α ≠ 0 := by
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  fin_cases α
  · exact Checks.st_triggered_ne_zero_of _ i 0 1 (by ext s t; fin_cases s <;> fin_cases t <;> simp [code422, pauli, Matrix.mul_apply, Fin.sum_univ_two])
  · exact Checks.st_triggered_ne_zero_of _ i 1 1 (by ext s t; fin_cases s <;> fin_cases t <;> simp [code422, pauli, Matrix.mul_apply, Fin.sum_univ_two])
  · exact Checks.st_triggered_ne_zero_of _ i 2 0 (by ext s t; fin_cases s <;> fin_cases t <;> simp [code422, pauli, h3, Matrix.mul_apply, Fin.sum_univ_two])

/-- The distance is at least two. -/
theorem code422_distTwo : DistTwo (code422.sector 0) := fun i E => ⟨(E 0 0 + E 1 1) / 2, by
  have h : ∀ α, code422.sector 0 * pauliAt i α * code422.sector 0 = 0 := fun α => Checks.st_sandwich_of_ne _ i α (ec_triggered i α)
  rw [se_siteOp_expand]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h, smul_zero, add_zero, Checks.sector_mul_self]⟩

/-- No stabilizer has weight one. -/
theorem code422_noWeightOne : code422.NoWeightOne :=
  (Checks.st_noWeightOne_iff _ code422_sector_ne_zero code422_distTwo).2 fun i α => Checks.st_sandwich_of_ne _ i α (ec_triggered i α)

end MemoryThermodynamics
