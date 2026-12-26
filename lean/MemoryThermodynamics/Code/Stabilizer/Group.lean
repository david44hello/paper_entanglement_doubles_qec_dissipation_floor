-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Code.Stabilizer.Pauli

/-!
# The commutative algebra of the checks: sectors and group elements

The checks commute, so they generate a commutative algebra. Sectors and group elements are products in that algebra.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-! ## Signs -/

/-- the sign of a syndrome bit squares to one -/
lemma st_sign_mul_self (b : ZMod 2) : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val = 1 := by
  rw [← mul_pow]; simp

/-- the sign of a sum of syndrome bits is the product of the signs -/
lemma st_sign_add (b c : ZMod 2) : (-1 : ℂ) ^ (b + c).val = (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ c.val := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  have h3 : (1 : ZMod 2).val = 1 := by decide
  rcases h b with rfl | rfl <;> rcases h c with rfl | rfl <;> simp [h2, h3]

/-- different syndrome bits have opposite signs -/
lemma st_sign_of_ne (b c : ZMod 2) (h : b ≠ c) : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ c.val = -1 := by
  have h1 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h3 : (1 : ZMod 2).val = 1 := by decide
  rcases h1 b with rfl | rfl <;> rcases h1 c with rfl | rfl <;> simp [h3] at h ⊢

/-! ## Lists of commuting matrices -/

/-- an ordered product of commuting Hermitian matrices is Hermitian -/
lemma st_isHermitian_list (g : Fin m → Op N) (hg : ∀ a, (g a).IsHermitian) (hc : ∀ a b, g a * g b = g b * g a) (l : List (Fin m)) :
    ((l.map g).prod).IsHermitian := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.IsHermitian, conjTranspose_mul, ih, hg a]
    refine ((Commute.list_prod_right _ _ fun x hx => ?_).eq).symm
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
    exact hc a b

/-- conjugation with an involution goes into an ordered product -/
lemma st_conj_list (σ : Op N) (hσ : σ * σ = 1) (g : Fin m → Op N) (l : List (Fin m)) :
    σ * (l.map g).prod * σ = (l.map fun a => σ * g a * σ).prod := by
  induction l with
  | nil => simp [hσ]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    calc σ * (g a * (l.map g).prod) * σ = σ * g a * 1 * (l.map g).prod * σ := by simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by rw [← hσ]; simp only [Matrix.mul_assoc]

namespace Checks
variable (S : Checks N m)

/-! ## The checks -/

/-- the sign of a check, as a complex number, squares to one -/
lemma st_check_sign (a : Fin m) : ((S.sign a : ℤ) : ℂ) * ((S.sign a : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (S.sign a) with h | h <;> simp [h]

/-- the square of a check is the identity -/
lemma st_check_mul_self (a : Fin m) : S.check a * S.check a = 1 := by
  rw [check, Matrix.smul_mul, Matrix.mul_smul, smul_smul, st_check_sign, one_smul, st_pauliString_mul_self]

/-- the checks are Hermitian -/
lemma st_check_isHermitian (a : Fin m) : (S.check a).IsHermitian := by
  rw [Matrix.IsHermitian, check, conjTranspose_smul, st_pauliString_conjTranspose]
  simp

/-- the checks commute -/
lemma st_check_commute (a b : Fin m) : S.check a * S.check b = S.check b * S.check a := by
  simp only [check, Matrix.smul_mul, Matrix.mul_smul, S.commute a b]
  rw [smul_comm]

/-- the checks are the images of involutions of a commutative algebra under an injective homomorphism -/
lemma st_exists_lift : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (f : R →ₐ[ℂ] Op N) (c : Fin m → R),
    Function.Injective f ∧ (∀ a, f (c a) = S.check a) ∧ ∀ a, c a * c a = 1 := by
  have hcomm : (Set.range S.check).Pairwise Commute := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    exact S.st_check_commute a b
  let _ : CommRing (Algebra.adjoin ℂ (Set.range S.check)) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ (Set.range S.check))) with
      mul_comm := (Algebra.isMulCommutative_adjoin ℂ hcomm).is_comm.comm }
  refine ⟨Algebra.adjoin ℂ (Set.range S.check), inferInstance, inferInstance, (Algebra.adjoin ℂ (Set.range S.check)).val,
    fun a => ⟨S.check a, Algebra.subset_adjoin ⟨a, rfl⟩⟩, Subtype.val_injective, fun a => rfl, fun a => ?_⟩
  exact Subtype.ext (S.st_check_mul_self a)

variable {R : Type} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] Op N) (c : Fin m → R)

/-- a sector as a product in the commutative algebra -/
lemma st_sector_lift (h : ∀ a, f (c a) = S.check a) (s : Fin m → ZMod 2) :
    S.sector s = f (∏ a, (2⁻¹ : ℂ) • (1 + (-1 : ℂ) ^ (s a).val • c a)) := by
  rw [sector, Fin.prod_univ_def, map_list_prod, List.map_map]
  congr 2
  funext a
  simp only [Function.comp_apply, map_smul, map_add, map_one, h]

/-- a group element as a product in the commutative algebra -/
lemma st_elem_lift (h : ∀ a, f (c a) = S.check a) (A : Finset (Fin m)) : S.elem A = f (∏ a ∈ A, c a) := by
  have h2 : ∏ a ∈ A, c a = ∏ a, if a ∈ A then c a else 1 := by simp
  rw [h2, elem, Fin.prod_univ_def, map_list_prod, List.map_map]
  congr 2
  funext a
  simp only [Function.comp_apply]
  split_ifs
  · rw [h]
  · rw [map_one]

/-- one factor of a sector: the check acts as its sign -/
lemma st_factor_mul (h2 : ∀ a, c a * c a = 1) (a : Fin m) (b : ZMod 2) :
    c a * ((2⁻¹ : ℂ) • (1 + (-1 : ℂ) ^ b.val • c a)) = (-1 : ℂ) ^ b.val • ((2⁻¹ : ℂ) • (1 + (-1 : ℂ) ^ b.val • c a)) := by
  rw [mul_smul_comm, smul_comm ((-1 : ℂ) ^ b.val)]
  congr 1
  rw [mul_add, mul_one, mul_smul_comm, h2, smul_add, smul_smul, st_sign_mul_self, one_smul, add_comm]

/-! ## Sectors -/

/-- a check acts on a sector as the sign of the syndrome -/
lemma st_check_mul_sector (a : Fin m) (s : Fin m → ZMod 2) : S.check a * S.sector s = (-1 : ℂ) ^ (s a).val • S.sector s := by
  obtain ⟨R, _, _, f, c, -, h, h2⟩ := S.st_exists_lift
  rw [S.st_sector_lift f c h, ← h a, ← map_mul, ← map_smul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ← mul_assoc,
    st_factor_mul c h2, smul_mul_assoc]

/-- sectors are Hermitian -/
lemma st_sector_isHermitian (s : Fin m → ZMod 2) : (S.sector s).IsHermitian := by
  refine st_isHermitian_list _ (fun a => ?_) (fun a b => ?_) _
  · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, S.st_check_isHermitian a, conjTranspose_one]
    simp
  · have h : Commute (S.check a) (S.check b) := S.st_check_commute a b
    exact ((((Commute.one_left _).add_left (((Commute.one_right _).add_right (h.smul_right _)).smul_left _)).smul_left _).smul_right _).eq

/-- sectors are idempotent -/
lemma st_sector_mul_self (s : Fin m → ZMod 2) : S.sector s * S.sector s = S.sector s := by
  obtain ⟨R, _, _, f, c, -, h, h2⟩ := S.st_exists_lift
  rw [S.st_sector_lift f c h, ← map_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  conv_lhs => rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, st_factor_mul c h2, smul_smul, st_sign_mul_self, one_smul, ← two_smul ℂ,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- different sectors are orthogonal -/
lemma st_sector_mul_of_ne (s t : Fin m → ZMod 2) (hst : s ≠ t) : S.sector s * S.sector t = 0 := by
  obtain ⟨R, _, _, f, c, -, h, h2⟩ := S.st_exists_lift
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hst
  rw [S.st_sector_lift f c h, S.st_sector_lift f c h, ← map_mul, ← Finset.prod_mul_distrib, Finset.prod_eq_zero (Finset.mem_univ a), map_zero]
  rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, st_factor_mul c h2, smul_smul, st_sign_of_ne _ _ ha, neg_one_smul, add_neg_cancel, smul_zero]

/-- the sectors sum to the identity -/
lemma st_sum_sector : ∑ s, S.sector s = 1 := by
  obtain ⟨R, _, _, f, c, -, h, h2⟩ := S.st_exists_lift
  simp only [S.st_sector_lift f c h]
  rw [← map_sum]
  have h3 := (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (ZMod 2)))
    fun a b => (2⁻¹ : ℂ) • (1 + (-1 : ℂ) ^ b.val • c a)).symm
  rw [Fintype.piFinset_univ] at h3
  rw [h3, Finset.prod_eq_one, map_one]
  intro a _
  have h4 : ∀ g : ZMod 2 → R, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  have h5 : (1 : ZMod 2).val = 1 := by decide
  rw [h4, h5, ZMod.val_zero, ← smul_add, pow_zero, one_smul, pow_one, neg_one_smul]
  have h6 : (1 + c a + (1 + -c a) : R) = (2 : ℂ) • (1 : R) := by rw [two_smul]; ring
  rw [h6, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- a sector is the average of the stabilizer group with the signs of its syndrome -/
lemma st_sector_eq_sum (s : Fin m → ZMod 2) :
    S.sector s = ((2 : ℂ) ^ m)⁻¹ • ∑ A : Finset (Fin m), (∏ a ∈ A, (-1 : ℂ) ^ (s a).val) • S.elem A := by
  obtain ⟨R, _, _, f, c, -, h, h2⟩ := S.st_exists_lift
  simp only [S.st_sector_lift f c h, S.st_elem_lift f c h]
  rw [Finset.prod_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_smul, inv_pow, Finset.prod_one_add, map_sum, Finset.powerset_univ]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_smul, map_smul]

/-- conjugation of a check with a one-site Pauli operator gives the sign that it triggers -/
lemma st_conj_check (i : Fin N) (α : Fin 3) (a : Fin m) :
    pauliAt i α * S.check a * pauliAt i α = (-1 : ℂ) ^ (S.triggered i α a).val • S.check a := by
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [triggered]
  split_ifs with h
  · rw [h, Matrix.mul_assoc, st_pauliAt_mul_self, Matrix.mul_one, ZMod.val_zero, pow_zero, one_smul]
  · obtain ⟨e, he, h3⟩ := st_pauliString_comm (Function.update (fun _ => 0) i α.succ) (S.letters a)
    rw [← st_pauliAt_eq] at h3
    have h4 : pauliAt i α * S.check a = e • (S.check a * pauliAt i α) := by
      rw [check, Matrix.mul_smul, h3, Matrix.smul_mul, smul_comm]
    rcases he with rfl | rfl
    · exact absurd (by rw [h4, one_smul]) h
    · rw [h4, Matrix.smul_mul, Matrix.mul_assoc, st_pauliAt_mul_self, Matrix.mul_one, h1, pow_one]

/-- a one-site Pauli operator commutes or anticommutes with a check -/
lemma st_pauliAt_check (i : Fin N) (α : Fin 3) (a : Fin m) :
    pauliAt i α * S.check a = (-1 : ℂ) ^ (S.triggered i α a).val • (S.check a * pauliAt i α) := by
  rw [← Matrix.smul_mul, ← st_conj_check, Matrix.mul_assoc _ (pauliAt i α), st_pauliAt_mul_self, Matrix.mul_one]

/-- a one-site Pauli operator permutes the sectors -/
lemma st_pauliAt_sector (i : Fin N) (α : Fin 3) (s : Fin m → ZMod 2) :
    pauliAt i α * S.sector s * pauliAt i α = S.sector (s + S.triggered i α) := by
  rw [sector, st_conj_list _ (st_pauliAt_mul_self i α), sector]
  congr 2
  funext a
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, st_pauliAt_mul_self, Matrix.mul_smul, Matrix.smul_mul,
    st_conj_check, smul_smul, Pi.add_apply, st_sign_add]

/-! ## Group elements -/

/-- a group element is `1` or `-1` times a Pauli string -/
lemma st_elem_eq (A : Finset (Fin m)) : ∃ (e : ℂ) (p : Fin N → Fin 4), (e = 1 ∨ e = -1) ∧ S.elem A = e • pauliString p := by
  have key : ∀ l : List (Fin m), ∃ (e : ℂ) (p : Fin N → Fin 4), (l.map fun a => if a ∈ A then S.check a else 1).prod = e • pauliString p := by
    intro l
    induction l with
    | nil => exact ⟨1, fun _ => 0, by simp [st_pauliString_zero]⟩
    | cons a l ih =>
      obtain ⟨e, p, h⟩ := ih
      rw [List.map_cons, List.prod_cons, h]
      split_ifs
      · obtain ⟨c, r, h2⟩ := st_pauliString_mul (S.letters a) p
        exact ⟨((S.sign a : ℤ) : ℂ) * e * c, r, by rw [check, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul, mul_assoc]⟩
      · exact ⟨e, p, Matrix.one_mul _⟩
  obtain ⟨e, p, h⟩ := key (List.finRange m)
  refine ⟨e, p, ?_, h⟩
  have hsq : S.elem A * S.elem A = 1 := by
    obtain ⟨R, _, _, f, c, -, h, h2⟩ := S.st_exists_lift
    rw [S.st_elem_lift f c h, ← map_mul, ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun a _ => h2 a), map_one]
  rw [show S.elem A = e • pauliString p from h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, st_pauliString_mul_self] at hsq
  have h0 := congrFun (congrFun hsq 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  exact mul_self_eq_one_iff.mp h0

/-- a group element acts on a sector as the product of the signs of the syndrome -/
lemma st_elem_mul_sector (A : Finset (Fin m)) (s : Fin m → ZMod 2) :
    S.elem A * S.sector s = (∏ a ∈ A, (-1 : ℂ) ^ (s a).val) • S.sector s := by
  obtain ⟨R, _, _, f, c, hf, h, h2⟩ := S.st_exists_lift
  have h3 := S.st_check_mul_sector
  simp only [S.st_sector_lift f c h, S.st_elem_lift f c h, ← h, ← map_mul, ← map_smul] at h3 ⊢
  congr 1
  set x := ∏ a, (2⁻¹ : ℂ) • (1 + (-1 : ℂ) ^ (s a).val • c a) with hx
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, ih, mul_smul_comm, hf (h3 a s), smul_smul, mul_comm]

end Checks

end MemoryThermodynamics
