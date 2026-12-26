-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic

/-!
# One site against the rest: site operators, reset, twirl
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {N m : ℕ}

/-! ## The split of one site from the rest -/

/-- `extend i b x` has the value `b` at the site `i`. -/
@[simp] lemma qs_extend_self (i : Fin N) (b : Fin 2) (x : {j // j ≠ i} → Fin 2) : extend i b x i = b := by
  simp [extend, Equiv.funSplitAt, Equiv.piSplitAt]

/-- `extend i b x` has the values `x` at the other sites. -/
@[simp] lemma qs_extend_coe (i : Fin N) (b : Fin 2) (x : {j // j ≠ i} → Fin 2) (j : {j // j ≠ i}) : extend i b x j = x j := by
  simp [extend, Equiv.funSplitAt, Equiv.piSplitAt, j.2]

/-- `extend i b x` has the values `x` at the other sites, for a site with a proof. -/
lemma qs_extend_ne (i : Fin N) (b : Fin 2) (x : {j // j ≠ i} → Fin 2) (j : Fin N) (h : j ≠ i) : extend i b x j = x ⟨j, h⟩ :=
  qs_extend_coe i b x ⟨j, h⟩

/-- Every basis state is an `extend`. -/
@[simp] lemma qs_extend_eta (i : Fin N) (y : Fin N → Fin 2) : extend i (y i) (fun j => y j) = y :=
  (Equiv.funSplitAt i (Fin 2)).symm_apply_apply y

/-- `extend i b` is injective. -/
lemma qs_extend_injective (i : Fin N) (b : Fin 2) : Function.Injective (extend i b) := fun x y h => by
  funext j; simpa using congrFun h j

/-- `extend i · x` is injective. -/
lemma qs_extend_injective_left (i : Fin N) (x : {j // j ≠ i} → Fin 2) : Function.Injective fun b => extend i b x := fun b c h => by
  simpa using congrFun h i

/-- A sum over all basis states is a double sum over the site `i` and the rest. -/
lemma qs_sum_split {M : Type*} [AddCommMonoid M] (i : Fin N) (f : (Fin N → Fin 2) → M) : ∑ y, f y = ∑ b, ∑ x, f (extend i b x) := by
  rw [← Equiv.sum_comp (Equiv.funSplitAt i (Fin 2)).symm f, Fintype.sum_prod_type]; rfl

/-! ## Site operators -/

/-- A site operator is `A ⊗ 1` after the split. -/
lemma qs_siteOp_eq_kronecker (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i A = (A ⊗ₖ (1 : Matrix ({j // j ≠ i} → Fin 2) ({j // j ≠ i} → Fin 2) ℂ)).submatrix (Equiv.funSplitAt i (Fin 2)) (Equiv.funSplitAt i (Fin 2)) := by
  ext x y
  simp [siteOp, Matrix.one_apply, funext_iff, Equiv.funSplitAt, Equiv.piSplitAt]

/-- The product with a site operator on the left, entry by entry. -/
lemma qs_siteOp_mul_apply (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Op N) (x y : Fin N → Fin 2) :
    (siteOp i A * M) x y = ∑ b, A (x i) b * M (extend i b fun j => x j) y := by
  rw [Matrix.mul_apply, qs_sum_split i]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single fun j : {j // j ≠ i} => x j]
  · simp +contextual [siteOp, qs_extend_ne]
  · intro z _ hz
    have : ¬ ∀ j, j ≠ i → x j = extend i b z j := fun h => hz (funext fun j => by simpa using (h j j.2).symm)
    simp only [siteOp, Matrix.of_apply, ite_eq_right this, zero_mul]
  · simp

/-- The product with a site operator on the right, entry by entry. -/
lemma qs_mul_siteOp_apply (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Op N) (x y : Fin N → Fin 2) :
    (M * siteOp i A) x y = ∑ b, M x (extend i b fun j => y j) * A b (y i) := by
  rw [Matrix.mul_apply, qs_sum_split i]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single fun j : {j // j ≠ i} => y j]
  · simp +contextual [siteOp, qs_extend_ne]
  · intro z _ hz
    have : ¬ ∀ j, j ≠ i → extend i b z j = y j := fun h => hz (funext fun j => by simpa using h j j.2)
    simp only [siteOp, Matrix.of_apply, ite_eq_right this, mul_zero]
  · simp

/-- The sandwich `A_i ρ B_i`, entry by entry. -/
lemma qs_sandwich_apply (i : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Op N) (x y : Fin N → Fin 2) :
    (siteOp i A * ρ * siteOp i B) x y = ∑ c, ∑ b, A (x i) b * ρ (extend i b fun j => x j) (extend i c fun j => y j) * B c (y i) := by
  rw [qs_mul_siteOp_apply]
  simp only [qs_siteOp_mul_apply, Finset.sum_mul]

/-- Site operators are additive, for finite sums. -/
lemma qs_siteOp_sum {ι : Type*} (s : Finset ι) (i : Fin N) (A : ι → Matrix (Fin 2) (Fin 2) ℂ) : siteOp i (∑ k ∈ s, A k) = ∑ k ∈ s, siteOp i (A k) := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.sum_apply]
  split <;> simp

lemma siteOp_one (i : Fin N) : siteOp i 1 = (1 : Op N) := by
  rw [qs_siteOp_eq_kronecker, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma siteOp_mul (i : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) : siteOp i A * siteOp i B = siteOp i (A * B) := by
  rw [qs_siteOp_eq_kronecker, qs_siteOp_eq_kronecker, qs_siteOp_eq_kronecker, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

lemma siteOp_conjTranspose (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) : (siteOp i A)ᴴ = siteOp i Aᴴ := by
  rw [qs_siteOp_eq_kronecker, qs_siteOp_eq_kronecker, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-! ## Product operators -/

/-- Product operators multiply site by site. -/
lemma qs_productOp_mul (σ τ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : productOp σ * productOp τ = productOp fun i => σ i * τ i := by
  ext x y
  simp only [Matrix.mul_apply, productOp, Matrix.of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

/-- The adjoint of a product operator. -/
lemma qs_productOp_conjTranspose (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : (productOp σ)ᴴ = productOp fun i => (σ i)ᴴ := by
  ext x y
  simp [productOp, Matrix.conjTranspose_apply]

/-- A product of diagonal matrices is diagonal. -/
lemma qs_productOp_diagonal (d : Fin N → Fin 2 → ℂ) : productOp (fun i => diagonal (d i)) = diagonal fun x => ∏ i, d i (x i) := by
  ext x y
  simp only [productOp, Matrix.of_apply, Matrix.diagonal_apply, Fintype.prod_ite_zero, funext_iff]
  congr

/-- The product of identities is the identity. -/
lemma qs_productOp_one : productOp (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  simp only [← Matrix.diagonal_one, qs_productOp_diagonal, Finset.prod_const_one]

/-- A site operator is a product operator. -/
lemma qs_siteOp_eq_productOp (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) : siteOp i A = productOp (Function.update (fun _ => 1) i A) := by
  ext x y
  have : ∀ k ∈ Finset.univ.erase i, Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A k (x k) (y k) = if x k = y k then 1 else 0 :=
    fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Matrix.one_apply]
  simp only [productOp, siteOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_congr rfl this, Finset.prod_boole]
  simp

/-- The trace of a product operator. -/
lemma qs_productOp_trace (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : (productOp σ).trace = ∏ i, (σ i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, productOp, Matrix.of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma siteOp_commute (i j : Fin N) (h : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) : siteOp i A * siteOp j B = siteOp j B * siteOp i A := by
  simp only [qs_siteOp_eq_productOp, qs_productOp_mul]
  congr 1; funext k
  by_cases hk : k = i
  · subst hk; simp [h]
  · simp [hk]

/-! ## Reduced states -/

/-- the reset as a tensor product, after the split of the site from the rest -/
lemma reset_eq_kronecker (i : Fin N) (σ : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Op N) :
    reset i σ ρ = (σ ⊗ₖ dropSite i ρ).submatrix (Equiv.funSplitAt i (Fin 2)) (Equiv.funSplitAt i (Fin 2)) := by
  ext x y; rfl

lemma dropSite_eq_traceFst (i : Fin N) (ρ : Op N) :
    dropSite i ρ = traceFst (ρ.submatrix (Equiv.funSplitAt i (Fin 2)).symm (Equiv.funSplitAt i (Fin 2)).symm) := by
  ext x y; rfl

lemma marginal_eq_traceSnd (i : Fin N) (ρ : Op N) :
    marginal i ρ = traceSnd (ρ.submatrix (Equiv.funSplitAt i (Fin 2)).symm (Equiv.funSplitAt i (Fin 2)).symm) := by
  ext x y; rfl

lemma trace_siteOp_mul (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Op N) : (siteOp i A * ρ).trace = (A * marginal i ρ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, qs_siteOp_mul_apply]
  simp only [Matrix.mul_apply, marginal, Matrix.of_apply, Finset.mul_sum]
  rw [qs_sum_split i]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp

/-- The reduced state of the rest is a sum of two blocks. -/
lemma qs_dropSite_eq_sum (i : Fin N) (ρ : Op N) : dropSite i ρ = ∑ b, ρ.submatrix (extend i b) (extend i b) := by
  ext x y; simp [dropSite, Matrix.sum_apply]

/-- The reduced state of a site is a sum of blocks. -/
lemma qs_marginal_eq_sum (i : Fin N) (ρ : Op N) : marginal i ρ = ∑ x, ρ.submatrix (fun b => extend i b x) (fun b => extend i b x) := by
  ext x y; simp [marginal, Matrix.sum_apply]

/-- The reduced state of the rest has the same trace. -/
lemma qs_trace_dropSite (i : Fin N) (ρ : Op N) : (dropSite i ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, dropSite, Matrix.of_apply]
  rw [qs_sum_split i, Finset.sum_comm]

/-- The reduced state of a site has the same trace. -/
lemma qs_trace_marginal (i : Fin N) (ρ : Op N) : (marginal i ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, marginal, Matrix.of_apply]
  rw [qs_sum_split i]

lemma IsState.dropSite {ρ : Op N} (hρ : IsState ρ) (i : Fin N) : IsState (dropSite i ρ) :=
  ⟨by rw [qs_dropSite_eq_sum]; exact Matrix.posSemidef_sum _ fun b _ => hρ.pos.submatrix _, by rw [qs_trace_dropSite, hρ.trace_one]⟩

lemma IsState.marginal {ρ : Op N} (hρ : IsState ρ) (i : Fin N) : IsState (marginal i ρ) :=
  ⟨by rw [qs_marginal_eq_sum]; exact Matrix.posSemidef_sum _ fun x _ => hρ.pos.submatrix _, by rw [qs_trace_marginal, hρ.trace_one]⟩

lemma IsFullState.dropSite {ρ : Op N} (hρ : IsFullState ρ) (i : Fin N) : IsFullState (dropSite i ρ) :=
  ⟨by rw [qs_dropSite_eq_sum, Fin.sum_univ_two]; exact (hρ.pos.submatrix (qs_extend_injective i 0)).add (hρ.pos.submatrix (qs_extend_injective i 1)),
    by rw [qs_trace_dropSite, hρ.trace_one]⟩

/-- The trace of a reset. -/
lemma qs_trace_reset (i : Fin N) (σ : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Op N) : (reset i σ ρ).trace = σ.trace * ρ.trace := by
  rw [reset_eq_kronecker, ← qs_trace_dropSite i ρ, ← Matrix.trace_kronecker]
  exact Equiv.sum_comp (Equiv.funSplitAt i (Fin 2)) fun z => (σ ⊗ₖ MemoryThermodynamics.dropSite i ρ) z z

lemma IsFullState.reset {ρ : Op N} (hρ : IsFullState ρ) (i : Fin N) {σ : Matrix (Fin 2) (Fin 2) ℂ} (hσ : IsFullState σ) :
    IsFullState (reset i σ ρ) :=
  ⟨by rw [reset_eq_kronecker]; exact (hσ.pos.kronecker (hρ.dropSite i).pos).submatrix (Equiv.injective _),
    by rw [qs_trace_reset, hσ.trace_one, hρ.trace_one, one_mul]⟩

/-! ## Pauli operators -/

lemma pauliAt_mul_self (i : Fin N) (α : Fin 3) : pauliAt i α * pauliAt i α = 1 := by
  rw [pauliAt, siteOp_mul, ← siteOp_one i]
  congr 1
  fin_cases α <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliAt_isHermitian (i : Fin N) (α : Fin 3) : (pauliAt i α).IsHermitian := by
  rw [Matrix.IsHermitian, pauliAt, siteOp_conjTranspose]
  congr 1
  fin_cases α <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.conjTranspose_apply]

/-- the average over the four Pauli operators is the reset to the maximally mixed qubit -/
lemma twirl (i : Fin N) (ρ : Op N) : ρ + ∑ α, pauliAt i α * ρ * pauliAt i α = (4 : ℂ) • reset i ((2⁻¹ : ℂ) • 1) ρ := by
  ext x y
  have hρ : ρ x y = ρ (extend i (x i) fun j => x j) (extend i (y i) fun j => y j) := by simp
  rw [Matrix.add_apply, hρ]
  simp only [Fin.sum_univ_three, Matrix.add_apply, pauliAt, qs_sandwich_apply, Matrix.smul_apply, reset, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, dropSite, Fin.sum_univ_two]
  generalize x i = a
  generalize y i = b
  have h2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  fin_cases a <;> fin_cases b <;> simp [pauli, h2] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-! ## The noise models are GKLS generators -/

/-- A finite sum of dissipators is a GKLS generator, for any finite index type. -/
lemma qs_isGKLS_of_sum {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] (L : ι → Matrix n n ℂ) (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (h : ∀ ρ, 𝓛 ρ = ∑ k, dissipator (L k) ρ) : IsGKLS 𝓛 :=
  ⟨0, Fintype.card ι, fun k => L ((Fintype.equivFin ι).symm k), Matrix.isHermitian_zero, fun ρ => by
    rw [h, Equiv.sum_comp (Fintype.equivFin ι).symm fun k => dissipator (L k) ρ]; simp⟩

/-- The dissipator, written out. -/
lemma qs_dissipator_apply {n : Type*} [Fintype n] [DecidableEq n] (L ρ : Matrix n n ℂ) :
    dissipator L ρ = L * ρ * Lᴴ - (2⁻¹ : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)) := by
  simp [dissipator, Matrix.mul_assoc]

/-- A rate goes into the jump operator as its square root. -/
lemma qs_dissipator_smul {n : Type*} [Fintype n] [DecidableEq n] (c : ℝ) (hc : 0 ≤ c) (L ρ : Matrix n n ℂ) :
    dissipator (((√c : ℝ) : ℂ) • L) ρ = (c : ℂ) • dissipator L ρ := by
  have h : ((√c : ℝ) : ℂ) * ((√c : ℝ) : ℂ) = (c : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  simp only [qs_dissipator_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, h,
    smul_sub, smul_add, mul_comm (2⁻¹ : ℂ)]

/-- The dissipators of the Kraus operators of a channel sum to the channel minus the identity. -/
lemma qs_sum_dissipator {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] (L : ι → Matrix n n ℂ) (hL : ∑ k, (L k)ᴴ * L k = 1) (ρ : Matrix n n ℂ) :
    ∑ k, dissipator (L k) ρ = ∑ k, L k * ρ * (L k)ᴴ - ρ := by
  simp only [qs_dissipator_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hL, one_mul, mul_one]
  rw [← two_smul ℂ ρ, smul_smul]; norm_num

/-- The Kraus operators `R |b⟩⟨c|` of the reset to `σ = R R†`. -/
def qs_kraus (R : Matrix (Fin 2) (Fin 2) ℂ) (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := .of fun s t => if t = p.2 then R s p.1 else 0

/-- The Kraus operators of the reset are complete when `σ` has trace one. -/
lemma qs_kraus_complete (R : Matrix (Fin 2) (Fin 2) ℂ) (hR : (R * Rᴴ).trace = 1) : ∑ p, (qs_kraus R p)ᴴ * qs_kraus R p = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.star_def] at hR
  ext s t
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply, qs_kraus, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases s <;> fin_cases t <;> simp <;> linear_combination hR

/-- The Kraus form of the reset. -/
lemma qs_reset_eq_sum (i : Fin N) (R : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Op N) :
    reset i (R * Rᴴ) ρ = ∑ p, siteOp i (qs_kraus R p) * ρ * (siteOp i (qs_kraus R p))ᴴ := by
  ext x y
  simp only [Matrix.sum_apply, siteOp_conjTranspose, qs_sandwich_apply]
  simp only [Fintype.sum_prod_type, reset, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dropSite, Matrix.mul_apply, Matrix.conjTranspose_apply, qs_kraus, Fin.sum_univ_two]
  simp
  ring

/-- A positive semidefinite matrix is `R R†`. -/
lemma qs_exists_sqrt {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) : ∃ R : Matrix n n ℂ, A = R * Rᴴ := by
  obtain ⟨a, ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨aᴴ, by rw [ha, Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose]⟩

/-- A product operator does not change when one of its sites is reset to its own state. -/
lemma qs_reset_productOp (i : Fin N) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : (σ i).trace = 1) : reset i (σ i) (productOp σ) = productOp σ := by
  ext x y
  simp only [reset, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dropSite, productOp]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  have h : ∀ b, ∏ k, σ k (extend i b (fun j => x j) k) (extend i b (fun j => y j) k) = σ i b b * ∏ k ∈ Finset.univ.erase i, σ k (x k) (y k) := fun b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), qs_extend_self, qs_extend_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [qs_extend_ne _ _ _ _ (Finset.ne_of_mem_erase hk), qs_extend_ne _ _ _ _ (Finset.ne_of_mem_erase hk)]
  simp only [h, ← Finset.sum_mul]
  rw [show ∑ b, σ i b b = 1 from hσ, one_mul]

/-- Reset noise, written out. -/
lemma qs_resetNoise_apply (γ : Fin N → ℝ) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Op N) :
    resetNoise γ σ ρ = ∑ i, (γ i : ℂ) • (reset i (σ i) ρ - ρ) := by
  simp [resetNoise, LinearMap.sum_apply]

/-- Pauli noise, written out. -/
lemma qs_pauliNoise_apply (γ : Fin N → Fin 3 → ℝ) (ρ : Op N) :
    pauliNoise γ ρ = ∑ i, ∑ α, (γ i α : ℂ) • (pauliAt i α * ρ * pauliAt i α - ρ) := by
  simp [pauliNoise, LinearMap.sum_apply, Matrix.mul_assoc]

/-- both noise models are GKLS generators, and their invariant states -/
theorem isGKLS_resetNoise (γ : Fin N → ℝ) (hγ : ∀ i, 0 ≤ γ i) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsState (σ i)) :
    IsGKLS (resetNoise γ σ) ∧ resetNoise γ σ (productOp σ) = 0 := by
  constructor
  · choose R hR using fun i => qs_exists_sqrt (σ i) (hσ i).pos
    refine qs_isGKLS_of_sum (fun k : Fin N × (Fin 2 × Fin 2) => ((√(γ k.1) : ℝ) : ℂ) • siteOp k.1 (qs_kraus (R k.1) k.2)) _ fun ρ => ?_
    rw [qs_resetNoise_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ∑ p, (siteOp i (qs_kraus (R i) p))ᴴ * siteOp i (qs_kraus (R i) p) = 1 := by
      simp only [siteOp_conjTranspose, siteOp_mul]
      rw [← qs_siteOp_sum, qs_kraus_complete _ (by rw [← hR i, (hσ i).trace_one]), siteOp_one]
    simp only [qs_dissipator_smul _ (hγ i), ← Finset.smul_sum]
    rw [qs_sum_dissipator _ hc, ← qs_reset_eq_sum, ← hR i]
  · rw [qs_resetNoise_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [qs_reset_productOp i σ (hσ i).trace_one, sub_self, smul_zero]

theorem isGKLS_pauliNoise (γ : Fin N → Fin 3 → ℝ) (hγ : ∀ i α, 0 ≤ γ i α) : IsGKLS (pauliNoise γ) ∧ pauliNoise γ (maxMixed N) = 0 := by
  constructor
  · refine qs_isGKLS_of_sum (fun k : Fin N × Fin 3 => ((√(γ k.1 k.2) : ℝ) : ℂ) • pauliAt k.1 k.2) _ fun ρ => ?_
    rw [qs_pauliNoise_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    rw [qs_dissipator_smul _ (hγ i α), qs_dissipator_apply, (pauliAt_isHermitian i α).eq, pauliAt_mul_self, one_mul, mul_one, ← two_smul ℂ ρ, smul_smul]
    norm_num
  · rw [qs_pauliNoise_apply]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => by simp [maxMixed, pauliAt_mul_self]

/-! ## Product states and their logarithm -/

/-- A positive definite matrix is `U diag(d) U†` with a unitary `U` and positive `d`. -/
lemma qs_exists_diagonal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosDef) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), Uᴴ * U = 1 ∧ (∀ k, 0 < d k) ∧ A = U * diagonal (fun k => (d k : ℂ)) * Uᴴ :=
  ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, Unitary.coe_star_mul_self hA.1.eigenvectorUnitary, hA.eigenvalues_pos, hA.1.spectral_theorem⟩

/-- A product of positive definite matrices is `U diag(∏ d) U†` with the product `U` of unitaries. -/
lemma qs_productOp_eq (σ U : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (d : Fin N → Fin 2 → ℝ) (h : ∀ i, σ i = U i * diagonal (fun k => (d i k : ℂ)) * (U i)ᴴ) :
    productOp σ = productOp U * diagonal (fun x => ((∏ i, d i (x i) : ℝ) : ℂ)) * (productOp U)ᴴ := by
  have : diagonal (fun x : Fin N → Fin 2 => ((∏ i, d i (x i) : ℝ) : ℂ)) = productOp fun i => diagonal fun k => (d i k : ℂ) := by
    rw [qs_productOp_diagonal]; simp
  rw [this, qs_productOp_conjTranspose, qs_productOp_mul, qs_productOp_mul]
  exact congrArg productOp (funext h)

/-- A product of unitaries is unitary. -/
lemma qs_productOp_unitary (U : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ i, (U i)ᴴ * U i = 1) : (productOp U)ᴴ * productOp U = 1 := by
  rw [qs_productOp_conjTranspose, qs_productOp_mul, funext h]; exact qs_productOp_one

/-- A product of positive definite matrices is positive definite. -/
lemma qs_productOp_posDef (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, (σ i).PosDef) : (productOp σ).PosDef := by
  choose U d hU hd h using fun i => qs_exists_diagonal (σ i) (hσ i)
  rw [qs_productOp_eq σ U d h]
  refine (Matrix.PosDef.diagonal fun x => ?_).mul_mul_conjTranspose_same ?_
  · exact_mod_cast Finset.prod_pos fun i _ => hd i (x i)
  · have hu : productOp U * (productOp U)ᴴ = 1 := mul_eq_one_comm.mp (qs_productOp_unitary U hU)
    exact Function.LeftInverse.injective (g := (productOp U)ᴴ.vecMul) fun v => by simp [Matrix.vecMul_vecMul, hu]

theorem isFullState_productOp (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, IsFullState (σ i)) : IsFullState (productOp σ) :=
  ⟨qs_productOp_posDef σ fun i => (hσ i).pos, by rw [qs_productOp_trace]; exact Finset.prod_eq_one fun i _ => (hσ i).trace_one⟩

theorem isFullState_maxMixed : IsFullState (maxMixed N) :=
  ⟨Matrix.PosDef.one.smul (by positivity), by simp [maxMixed, Matrix.trace_smul, Matrix.trace_one]⟩

/-- The conjugation of a site operator with a product of unitaries acts on the site only. -/
lemma qs_productOp_conj_siteOp (U : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ i, (U i)ᴴ * U i = 1) (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    productOp U * siteOp i A * (productOp U)ᴴ = siteOp i (U i * A * (U i)ᴴ) := by
  rw [qs_siteOp_eq_productOp, qs_siteOp_eq_productOp, qs_productOp_conjTranspose, qs_productOp_mul, qs_productOp_mul]
  congr 1; funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk, mul_eq_one_comm.mp (h k)]

/-- A diagonal site operator. -/
lemma qs_siteOp_diagonal (i : Fin N) (d : Fin 2 → ℂ) : siteOp i (diagonal d) = diagonal fun x => d (x i) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [siteOp]
  · rw [Matrix.diagonal_apply_ne _ hxy, siteOp, Matrix.of_apply]
    split
    · next h => exact Matrix.diagonal_apply_ne _ fun hi => hxy (funext fun j => if hj : j = i then hj ▸ hi else h j hj)
    · rfl

/-- the logarithm of a product operator is the sum of the logarithms at the sites -/
theorem matLog_productOp (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (hσ : ∀ i, (σ i).PosDef) : matLog (productOp σ) = ∑ i, siteOp i (matLog (σ i)) := by
  choose U d hU hd h using fun i => qs_exists_diagonal (σ i) (hσ i)
  have hD : ∀ {n : Type} [Fintype n] [DecidableEq n] (e : n → ℝ), (diagonal fun k => (e k : ℂ)).IsHermitian := fun e =>
    Matrix.isHermitian_diagonal_iff.mpr fun k => Complex.conj_ofReal (e k)
  have hsite : ∀ i, siteOp i (matLog (σ i)) = productOp U * siteOp i (diagonal fun k => ((Real.log (d i k) : ℝ) : ℂ)) * (productOp U)ᴴ := fun i => by
    rw [qs_productOp_conj_siteOp U hU, h i, matLog_conj _ _ (hU i) (hD _), matLog_diagonal]
  rw [qs_productOp_eq σ U d h, matLog_conj _ _ (qs_productOp_unitary U hU) (hD _), matLog_diagonal]
  simp only [hsite, ← Finset.sum_mul, ← Finset.mul_sum, qs_siteOp_diagonal]
  congr 2
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.sum_apply, Real.log_prod fun i _ => (hd i (x i)).ne']
  · simp [Matrix.sum_apply, hxy]

end MemoryThermodynamics
