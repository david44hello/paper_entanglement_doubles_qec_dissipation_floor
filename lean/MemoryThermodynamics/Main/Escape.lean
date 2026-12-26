-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Main.Davies
public import MemoryThermodynamics.Main.IndependentChecks

/-!
# Theorem 3.6: families of codes with a uniform inequality, and the collapse of the bound

Part (1) is for every family of stabilizer Hamiltonians with one constant in the modified logarithmic Sobolev inequality. Part (2) proves that this
constant is at most every rate with which a traceless Hermitian matrix that is not zero decays, so that a small rate makes the bound small.
-/

public section

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace MemoryThermodynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### A quadratic lower bound for the relative entropy -/

lemma es_scalar (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) : (p - q) ^ 2 / 4 ≤ p * Real.log p - p * Real.log q - p + q := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp only [zero_mul, zero_sub, sub_zero, neg_sq, neg_zero, zero_add]; nlinarith
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ a ^ 2 = p := ⟨√p, Real.sqrt_pos.2 hp', Real.sq_sqrt hp⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ b ^ 2 = q := ⟨√q, Real.sqrt_pos.2 hq, Real.sq_sqrt hq.le⟩
  have ha1 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h1
  have h2 : a ^ 2 * (Real.log b - Real.log a) ≤ a * b - a ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    have h4 : a ^ 2 * (b / a - 1) = a * b - a ^ 2 := by field_simp
    linarith
  rw [Real.log_pow, Real.log_pow]
  push_cast
  have h5 : (a ^ 2 - b ^ 2) ^ 2 / 4 ≤ (a - b) ^ 2 := by
    have h6 : (a ^ 2 - b ^ 2) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by ring
    have h7 : (a + b) ^ 2 ≤ 4 := by nlinarith
    rw [h6]; nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (a - b))]
  nlinarith

/-- `D(ρ ‖ σ) ≥ Tr (ρ - σ)² / 4` for states -/
lemma es_pinsker (ρ σ : Matrix n n ℂ) (hρ : IsState ρ) (hσ : IsFullState σ) : ((ρ - σ) * (ρ - σ)).trace.re / 4 ≤ relEnt ρ σ := by
  obtain ⟨U, hU, eρ⟩ := eb_exists_diag ρ hρ.pos.isHermitian
  obtain ⟨V, hV, eσ⟩ := eb_exists_diag σ hσ.pos.isHermitian
  have sp := eb_sum_eigenvalues ρ hρ.pos.isHermitian hρ.trace_one
  have sq := eb_sum_eigenvalues σ hσ.pos.isHermitian hσ.trace_one
  have hp := hρ.pos.eigenvalues_nonneg
  have hq := hσ.pos.eigenvalues_pos
  generalize hρ.pos.isHermitian.eigenvalues = p at eρ sp hp
  generalize hσ.pos.isHermitian.eigenvalues = q at eσ sq hq
  have hp1 : ∀ i, p i ≤ 1 := fun i => by rw [← sp]; exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hq1 : ∀ i, q i ≤ 1 := fun i => by rw [← sq]; exact Finset.single_le_sum (fun j _ => (hq j).le) (Finset.mem_univ i)
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hM : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV', Matrix.mul_one, hU]
  have hM' : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := mul_eq_one_comm.mp hM
  have h1 : (ρ * ρ).trace.re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * p i ^ 2 := by
    rw [eρ, eb_mul_diag U hU, eb_trace_diag U hU, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, eb_row_sum _ hM, one_mul, ← Complex.ofReal_mul, Complex.ofReal_re, pow_two]
  have h2 : (σ * σ).trace.re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * q j ^ 2 := by
    rw [eσ, eb_mul_diag V hV, eb_trace_diag V hV, Complex.re_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, eb_col_sum _ hM', one_mul, ← Complex.ofReal_mul, Complex.ofReal_re, pow_two]
  have h3 : (ρ * σ).trace.re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (p i * q j) := by rw [eρ, eσ, eb_trace_mul_diag]
  have h4 : ((ρ - σ) * (ρ - σ)).trace.re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (p i - q j) ^ 2 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm σ ρ,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]
  conv_rhs => rw [eρ, eσ, eb_relEnt_diag U V hU hV p q (by rw [sp, sq])]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (es_scalar (p i) (q j) (hp i) (hp1 i) (hq j) (hq1 j)) (Complex.normSq_nonneg _)

/-- **Theorem 3.6 (2), the constant and the spectral gap** (Kastoryano and Temme, proved in the library). If a traceless Hermitian
`Y ≠ 0` decays with the rate `gap`, `𝓛(Y) = -gap Y`, then every constant in the modified logarithmic Sobolev inequality is at most `gap`.
This holds for every such rate, so in particular for the smallest one. For a generator that is self-adjoint for a weighted inner product and has
only one invariant state, this is the spectral gap. In general the gap can belong to a complex eigenvalue, and then the theorem does not speak about it. -/
theorem mlsi_le_gap (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h𝓛 : IsGKLS 𝓛) (σ : Matrix n n ℂ) (hσ : IsFullState σ) (hinv : 𝓛 σ = 0) (α : ℝ)
    (hM : IsMLSI 𝓛 σ α) (Y : Matrix n n ℂ) (hY : Y.IsHermitian) (hY0 : Y ≠ 0) (hYt : Y.trace = 0) (gap : ℝ) (hgap : 𝓛 Y = -(gap : ℂ) • Y) :
    α ≤ gap := by
  have hs : ∀ r : ℝ, (σ + (r : ℂ) • Y).IsHermitian := fun r => hσ.pos.isHermitian.add (hY.smul (by simp [IsSelfAdjoint]))
  obtain ⟨ε, hε, hfull⟩ : ∃ ε : ℝ, 0 < ε ∧ IsFullState (σ + (ε : ℂ) • Y) := by
    have hlim : ∀ x y, Tendsto (fun r : ℝ => (σ + (r : ℂ) • Y) x y) (𝓝[>] 0) (𝓝 (σ x y)) := fun x y => by
      have hc : Continuous fun r : ℝ => (σ + (r : ℂ) • Y) x y := by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
      have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h1
    have h := (ep_matLog_tendsto (𝓝[>] (0 : ℝ)) (fun r => σ + (r : ℂ) • Y) σ hs hσ.pos hlim).1
    obtain ⟨ε, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1, by rw [Matrix.trace_add, Matrix.trace_smul, hYt, smul_zero, add_zero, hσ.trace_one]⟩
  let ρ : ℝ → Matrix n n ℂ := fun t => σ + ((ε * Real.exp (-(gap * t)) : ℝ) : ℂ) • Y
  have hev : IsEvolution (commutator (0 : Matrix n n ℂ) + 𝓛) ρ := fun t x y => by
    have h1 : HasDerivAt (fun s : ℝ => ε * Real.exp (-(gap * s))) (ε * (Real.exp (-(gap * t)) * -gap)) t := by
      have h := (((hasDerivAt_id t).const_mul gap).neg.exp).const_mul ε
      simpa using h
    have h2 := (h1.ofReal_comp.mul_const (Y x y)).const_add (σ x y)
    have e : (commutator (0 : Matrix n n ℂ) + 𝓛) (ρ t) x y = ((ε * (Real.exp (-(gap * t)) * -gap) : ℝ) : ℂ) * Y x y := by
      rw [LinearMap.add_apply, dv_commutator_apply]
      simp only [ρ, Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add, map_add, map_smul, hinv, hgap, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [e]; exact h2
  have h0 : IsState (ρ 0) := by simpa [ρ] using ⟨hfull.pos.posSemidef, hfull.trace_one⟩
  have hdec := (passive_decay 𝓛 h𝓛 σ hσ hinv 0 Matrix.isHermitian_zero (by simp) α hM ρ hev h0).1
  generalize relEnt (ρ 0) σ = D at hdec
  have hT : 0 < (Y * Y).trace.re := by
    have h1 : (Yᴴ * Y).PosSemidef := posSemidef_conjTranspose_mul_self Y
    have h2 := Complex.nonneg_iff.1 h1.trace_nonneg
    rw [hY.eq] at h2
    refine lt_of_le_of_ne h2.1 fun h3 => hY0 ?_
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, hY.eq]
    exact Complex.ext h3.symm h2.2.symm
  obtain ⟨A, hA, hAdef⟩ : ∃ A : ℝ, 0 < A ∧ A = ε ^ 2 * (Y * Y).trace.re / 4 := ⟨_, by positivity, rfl⟩
  have hlow : ∀ t, 0 ≤ t → A * Real.exp (-(2 * gap * t)) ≤ D * Real.exp (-(2 * α * t)) := fun t ht => by
    obtain ⟨h1, h2⟩ := hdec t ht
    refine le_trans ?_ h2
    have h3 := es_pinsker (ρ t) σ h1 hσ
    have e1 : ρ t - σ = ((ε * Real.exp (-(gap * t)) : ℝ) : ℂ) • Y := by simp only [ρ]; abel
    have e2 : (ε * Real.exp (-(gap * t))) * (ε * Real.exp (-(gap * t))) = ε ^ 2 * Real.exp (-(2 * gap * t)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add, ← sq]; congr 2; ring
    rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, e2] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [hAdef]; ring
  by_contra hcon
  have hδ : 0 < α - gap := sub_pos.2 (not_le.1 hcon)
  have h4 : ∀ t, 0 ≤ t → A * (2 * (α - gap) * t + 1) ≤ D := fun t ht => by
    have h5 := mul_le_mul_of_nonneg_right (hlow t ht) (Real.exp_pos (2 * α * t)).le
    have k1 : A * Real.exp (-(2 * gap * t)) * Real.exp (2 * α * t) = A * Real.exp (-(2 * gap * t) + 2 * α * t) := by rw [mul_assoc, ← Real.exp_add]
    have k2 : D * Real.exp (-(2 * α * t)) * Real.exp (2 * α * t) = D := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [k1, k2] at h5
    have h6 := Real.add_one_le_exp (-(2 * gap * t) + 2 * α * t)
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h6) hA.le) h5
    ring
  have hD : 0 < D := lt_of_lt_of_le hA (by simpa using h4 0 le_rfl)
  have h7 := h4 (D / (2 * A * (α - gap))) (by positivity)
  have h8 : A * (2 * (α - gap) * (D / (2 * A * (α - gap))) + 1) = D + A := by field_simp
  linarith

lemma es_gibbs_commute (β : ℝ) (H : Matrix n n ℂ) : H * gibbs β H = gibbs β H * H := by
  unfold gibbs
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ ((Commute.refl H).cfc_real _).eq.symm

section Families
variable {a : Type*} [Fintype a] [DecidableEq a] {ι : Type*}

/-- **Theorem 3.6 (1), families of codes with one constant.** The hypothesis `hM` says that `α₀ > 0` is a constant of the ordinary inequality for
all members of the family. That two-dimensional toric and surface codes and Abelian quantum doubles have one under the mixing hypotheses of
Stengele et al. is their theorem, it is not stated here. Then, for every initial state (pure, rank-deficient, or full rank), the relative entropy
to the Gibbs state falls at least as fast as `e^{-2 α₀ t}` under the passive evolution of every member. With recovery and ancillas the entropy
production of the noise, plus the sum of the trace expressions `entProd (𝓔 k) (σE k) ρ` of the recovery, is at least `2 α₀` times the divergence
of the joint distribution of the checks in `A`. If the checks are independent, the couplings on `A` are equal and the binary divergence of the mean
defect density is at least `c₀`, it is at least `2 α₀ |A| c₀`, which grows with the number of checks if `c₀ > 0`. In the Gibbs state the relative
entropy and the entropy production of the noise are zero. The `𝓔 k` are any linear maps with reference states `σE k` of full rank, and the only
other assumption is that this sum is not negative in this state. For GKLS generators with the invariant states `σE k` it is the entropy
production of the recovery, and `spohn` gives the assumption. -/
theorem uniform_floor (N m : ι → ℕ) (S : ∀ L, Checks (N L) (m L)) (J : ∀ L, Fin (m L) → ℝ) (β : ℝ) (𝓛 : ∀ L, Op (N L) →ₗ[ℂ] Op (N L))
    (h𝓛 : ∀ L, IsGKLS (𝓛 L)) (hinv : ∀ L, 𝓛 L (gibbs β ((S L).hamiltonian (J L))) = 0) (α₀ : ℝ) (hα : 0 < α₀)
    (hM : ∀ L, IsMLSI (𝓛 L) (gibbs β ((S L).hamiltonian (J L))) α₀) (L : ι) :
    (∀ ρ : ℝ → Op (N L), IsEvolution (commutator ((S L).hamiltonian (J L)) + 𝓛 L) ρ → IsState (ρ 0) → ∀ t, 0 ≤ t →
      relEnt (ρ t) (gibbs β ((S L).hamiltonian (J L))) ≤ relEnt (ρ 0) (gibbs β ((S L).hamiltonian (J L))) * Real.exp (-(2 * α₀ * t))) ∧
    (∀ (τ : Matrix a a ℂ) (_ : IsFullState τ) {κ : Type*} [Fintype κ]
      (𝓔 : κ → Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ →ₗ[ℂ] Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ)
      (σE : κ → Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ) (ρ : Matrix ((Fin (N L) → Fin 2) × a) ((Fin (N L) → Fin 2) × a) ℂ)
      (_ : IsFullState ρ) (_ : ∀ k, IsFullState (σE k)) (_ : 0 ≤ ∑ k, entProd (𝓔 k) (σE k) ρ) (A : Finset (Fin (m L))),
      2 * α₀ * klDivergence ((S L).outcomes (traceSnd ρ) A) ((S L).outcomes (gibbs β ((S L).hamiltonian (J L))) A) ≤
        entProd (ampl (𝓛 L)) (gibbs β ((S L).hamiltonian (J L)) ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ ∧
      ∀ J₀ c₀ : ℝ, (S L).Independent → (∀ b ∈ A, J L b = J₀) → A.Nonempty →
        c₀ ≤ binaryKL ((∑ b ∈ A, (S L).defect (traceSnd ρ) b) / A.card) (1 / (1 + Real.exp (2 * β * J₀))) →
        2 * α₀ * A.card * c₀ ≤ entProd (ampl (𝓛 L)) (gibbs β ((S L).hamiltonian (J L)) ⊗ₖ τ) ρ + ∑ k, entProd (𝓔 k) (σE k) ρ) ∧
    relEnt (gibbs β ((S L).hamiltonian (J L))) (gibbs β ((S L).hamiltonian (J L))) = 0 ∧
    entProd (𝓛 L) (gibbs β ((S L).hamiltonian (J L))) (gibbs β ((S L).hamiltonian (J L))) = 0 := by
  have hH : ((S L).hamiltonian (J L)).IsHermitian := dv_hamiltonian_isHermitian (S L) (J L)
  have hσ : IsFullState (gibbs β ((S L).hamiltonian (J L))) := (dv_gibbs_full β _ hH).1
  refine ⟨fun ρ hev h0 t ht => ?_, fun τ hτ κ _ 𝓔 σE ρ hρ hσE hE A => ?_, ?_, ?_⟩
  · exact ((passive_decay (𝓛 L) (h𝓛 L) _ hσ (hinv L) _ hH (es_gibbs_commute β _) α₀ (hM L) ρ hev h0).1 t ht).2
  · obtain ⟨h1, h2, h3⟩ := check_floor (S L) (J L) β (𝓛 L) (h𝓛 L) (hinv L) α₀ hα (hM L) τ hτ 𝓔 σE ρ hρ hσE hE A
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * α₀)
    refine ⟨by linarith, fun J₀ c₀ hI hJ hA hc => ?_⟩
    obtain ⟨-, -, h5, h6⟩ := check_floor_independent (S L) hI (J L) β (traceSnd ρ) (dv_full_traceSnd hρ) A
    have h7 := h6 J₀ hJ hA
    have h8 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    have h9 := mul_le_mul_of_nonneg_left (h8.trans (h7.trans h5)) (by positivity : 0 ≤ 2 * α₀)
    rw [mul_assoc]; linarith
  · simp [relEnt]
  · simp [entProd]

/-- **Theorem 3.6 (2), collapse of the bound.** `L ≥ 1` is the linear size. If a decay rate `gap L` is at most `C e^{-c β L^κ}` with
`β, c, κ > 0` (the paper has this for a free-energy bottleneck, which is not formalized), then every constant `α L` of the ordinary inequality is
at most that. If the number of qubits and the norm of the Hamiltonian are at most `C' L^D`, then for every family of states (pure, rank-deficient,
or full rank) the lower bound `2 α_L D(ρ ‖ ρ_th)` of Theorem 3.4 (2) is at most an explicit number that tends to zero. `Examples.lean` has a simple
growing family that fulfils all hypotheses: no checks, Hamiltonian zero, and a noise whose rate decays with `L`. -/
theorem mlsi_collapse (N m : ℕ → ℕ) (S : ∀ L, Checks (N L) (m L)) (J : ∀ L, Fin (m L) → ℝ) (β : ℝ) (hβ : 0 < β) (𝓛 : ∀ L, Op (N L) →ₗ[ℂ] Op (N L))
    (h𝓛 : ∀ L, IsGKLS (𝓛 L)) (hinv : ∀ L, 𝓛 L (gibbs β ((S L).hamiltonian (J L))) = 0) (α : ℕ → ℝ)
    (hM : ∀ L, IsMLSI (𝓛 L) (gibbs β ((S L).hamiltonian (J L))) (α L)) (gap : ℕ → ℝ) (Y : ∀ L, Op (N L))
    (hY : ∀ L, (Y L).IsHermitian ∧ Y L ≠ 0 ∧ (Y L).trace = 0 ∧ 𝓛 L (Y L) = -(gap L : ℂ) • Y L) (C c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hgap : ∀ L : ℕ, 1 ≤ L → gap L ≤ C * Real.exp (-(c * β * (L : ℝ) ^ κ))) (h : ℕ → ℝ) (C' : ℝ) (D : ℕ)
    (hN : ∀ L : ℕ, 1 ≤ L → (N L : ℝ) ≤ C' * (L : ℝ) ^ D) (hh : ∀ L : ℕ, 1 ≤ L → h L ≤ C' * (L : ℝ) ^ D)
    (hH : ∀ L, ((h L : ℂ) • 1 - (S L).hamiltonian (J L)).PosSemidef ∧ ((h L : ℂ) • 1 + (S L).hamiltonian (J L)).PosSemidef) :
    (∀ L : ℕ, α L ≤ gap L) ∧ (∀ L : ℕ, 1 ≤ L → α L ≤ C * Real.exp (-(c * β * (L : ℝ) ^ κ))) ∧
    ∀ ρ : ∀ L, Op (N L), (∀ L, IsState (ρ L)) →
      (∀ L : ℕ, 1 ≤ L → 2 * α L * relEnt (ρ L) (gibbs β ((S L).hamiltonian (J L))) ≤
        2 * |C| * Real.exp (-(c * β * (L : ℝ) ^ κ)) * ((Real.log 2 + 2 * β) * (C' * (L : ℝ) ^ D))) ∧
      Tendsto (fun L : ℕ => 2 * |C| * Real.exp (-(c * β * (L : ℝ) ^ κ)) * ((Real.log 2 + 2 * β) * (C' * (L : ℝ) ^ D))) atTop (𝓝 0) := by
  have hHh : ∀ L, ((S L).hamiltonian (J L)).IsHermitian := fun L => dv_hamiltonian_isHermitian (S L) (J L)
  have hσ : ∀ L, IsFullState (gibbs β ((S L).hamiltonian (J L))) := fun L => (dv_gibbs_full β _ (hHh L)).1
  have h1 : ∀ L, α L ≤ gap L := fun L =>
    mlsi_le_gap (𝓛 L) (h𝓛 L) _ (hσ L) (hinv L) (α L) (hM L) (Y L) (hY L).1 (hY L).2.1 (hY L).2.2.1 (gap L) (hY L).2.2.2
  refine ⟨h1, fun L hL => (h1 L).trans (hgap L hL), fun ρ hρ => ⟨fun L hL => ?_, ?_⟩⟩
  · have hD0 := relEnt_nonneg (ρ L) _ (hρ L).pos (hσ L).pos (by rw [(hρ L).trace_one, (hσ L).trace_one])
    have hD1 := dv_relEnt_gibbs_le β (h L) _ hβ.le (hHh L) (hH L).1 (hH L).2 (ρ L) (hρ L)
    have hlog : Real.log (Fintype.card (Fin (N L) → Fin 2)) = N L * Real.log 2 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlog] at hD1
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hD2 : relEnt (ρ L) (gibbs β ((S L).hamiltonian (J L))) ≤ (Real.log 2 + 2 * β) * (C' * (L : ℝ) ^ D) := by
      have k1 := mul_le_mul_of_nonneg_right (hN L hL) hl2.le
      have k2 := mul_le_mul_of_nonneg_left (hh L hL) (by positivity : 0 ≤ 2 * β)
      linarith
    have hα : α L ≤ |C| * Real.exp (-(c * β * (L : ℝ) ^ κ)) :=
      ((h1 L).trans (hgap L hL)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc 2 * α L * relEnt (ρ L) (gibbs β ((S L).hamiltonian (J L)))
        ≤ 2 * (|C| * Real.exp (-(c * β * (L : ℝ) ^ κ))) * relEnt (ρ L) (gibbs β ((S L).hamiltonian (J L))) :=
          mul_le_mul_of_nonneg_right (by linarith) hD0
      _ ≤ 2 * (|C| * Real.exp (-(c * β * (L : ℝ) ^ κ))) * ((Real.log 2 + 2 * β) * (C' * (L : ℝ) ^ D)) :=
          mul_le_mul_of_nonneg_left hD2 (by positivity)
      _ = _ := by ring
  · -- `L^D e^{-b L^κ} → 0`: substitute `x = L^κ`
    have hb : 0 < c * β := mul_pos hc hβ
    have k1 : Tendsto (fun L : ℕ => (L : ℝ) ^ κ) atTop atTop := (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
    have k2 : Tendsto (fun x : ℝ => x ^ ((D : ℝ) / κ) * Real.exp (-(c * β) * x)) atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hb
    have k3 := (k2.comp k1).const_mul (2 * |C| * (Real.log 2 + 2 * β) * C')
    rw [mul_zero] at k3
    refine k3.congr fun L => ?_
    have k4 : ((L : ℝ) ^ κ) ^ ((D : ℝ) / κ) = (L : ℝ) ^ D := by
      rw [← Real.rpow_mul (Nat.cast_nonneg L), mul_div_cancel₀ _ hκ.ne', Real.rpow_natCast]
    simp only [Function.comp_apply, k4, neg_mul]
    ring

end Families

end MemoryThermodynamics
