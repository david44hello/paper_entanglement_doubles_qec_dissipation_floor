-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic

/-!
# The variational form behind data processing

With `ρ = Σ p_i |u_i⟩⟨u_i|`, `τ = Σ q_j |v_j⟩⟨v_j|` and `c_ji = ⟨v_j|u_i⟩` the relative entropy is the limit `T → ∞` of
`f(T) - Tr ρ ln (1 + T)`, where `f(T) = Σ |c_ji|² p_i (ln (q_j + T p_i) - ln q_j)`. The derivative `f'(t)` is the maximum over
all matrices `X` of the form `2 Re Tr X† ρ - Tr X† τ X - t Tr X ρ X†`. This form is linear in `(ρ, τ)`, and by the
Kadison–Schwarz inequality it does not grow under channels. So the relative entropy is jointly convex and monotone.
-/

@[expose] public section

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- The form `2 Re Tr X† ρ - Tr X† τ X - t Tr X ρ X†`. -/
noncomputable def ecForm {n : Type*} [Fintype n] (t : ℝ) (ρ τ X : Matrix n n ℂ) : ℝ :=
  2 * (Xᴴ * ρ).trace.re - (Xᴴ * τ * X).trace.re - t * (X * ρ * Xᴴ).trace.re

/-- a matrix of full rank is diagonal with positive entries in some orthonormal basis -/
lemma ec_diag (ρ : Matrix n n ℂ) (hρ : ρ.PosDef) : ∃ (U : Matrix n n ℂ) (p : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i, 0 < p i) ∧
    ρ = U * diagonal (fun i => (p i : ℂ)) * Uᴴ := by
  refine ⟨hρ.1.eigenvectorUnitary, hρ.1.eigenvalues, ?_, ?_, hρ.eigenvalues_pos, ?_⟩
  · exact Unitary.coe_star_mul_self hρ.1.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hρ.1.eigenvectorUnitary
  · conv_lhs => rw [hρ.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl

/-- the trace of a product `x† c diag p`, in coordinates -/
lemma ec_trace_a (x c : Matrix n n ℂ) (p : n → ℝ) :
    (xᴴ * (c * diagonal (fun i => (p i : ℂ)))).trace.re = ∑ j, ∑ i, ((x j i).re * (c j i).re + (x j i).im * (c j i).im) * p i := by
  rw [Finset.sum_comm]
  simp only [trace, diag_apply, mul_apply (M := xᴴ), mul_diagonal, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- the trace of `x† diag q x`, in coordinates -/
lemma ec_trace_b (x : Matrix n n ℂ) (q : n → ℝ) :
    (xᴴ * (diagonal (fun j => (q j : ℂ)) * x)).trace.re = ∑ j, ∑ i, Complex.normSq (x j i) * q j := by
  rw [Finset.sum_comm]
  simp only [trace, diag_apply, mul_apply (M := xᴴ), diagonal_mul, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- the trace of `x diag p x†`, in coordinates -/
lemma ec_trace_c (x : Matrix n n ℂ) (p : n → ℝ) :
    (x * diagonal (fun i => (p i : ℂ)) * xᴴ).trace.re = ∑ j, ∑ i, Complex.normSq (x j i) * p i := by
  simp only [trace, diag_apply, mul_apply (N := xᴴ), mul_diagonal, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- the elementary inequality of one coefficient: `2 Re (x̄ c) p - m |x|² ≤ |c|² p² / m` -/
lemma ec_scalar (x c : ℂ) (p m : ℝ) (hm : 0 < m) :
    2 * ((x.re * c.re + x.im * c.im) * p) - Complex.normSq x * m ≤ Complex.normSq c * (p * (p / m)) := by
  have h : Complex.normSq c * (p * (p / m)) = Complex.normSq c * p ^ 2 / m := by ring
  rw [h, le_div_iff₀ hm, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [sq_nonneg (m * x.re - p * c.re), sq_nonneg (m * x.im - p * c.im)]

/-- the case of equality -/
lemma ec_scalar_eq (c : ℂ) (p m : ℝ) (hm : 0 < m) :
    2 * ((((p / m : ℝ) * c : ℂ).re * c.re + ((p / m : ℝ) * c : ℂ).im * c.im) * p) - Complex.normSq ((p / m : ℝ) * c : ℂ) * m =
      Complex.normSq c * (p * (p / m)) := by
  have h : m ≠ 0 := hm.ne'
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.normSq_apply]
  field_simp
  ring

/-- the form in coordinates, for `ρ = U diag p U†`, `τ = V diag q V†` and `X = V x U†` -/
lemma ec_form_coord (U V x : Matrix n n ℂ) (p q : n → ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (t : ℝ) :
    ecForm t (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) (V * diagonal (fun i => (q i : ℂ)) * Vᴴ) (V * x * Uᴴ) =
      ∑ j, ∑ i, (2 * (((x j i).re * ((Vᴴ * U) j i).re + (x j i).im * ((Vᴴ * U) j i).im) * p i) - Complex.normSq (x j i) * (q j + t * p i)) := by
  have h1 : ((V * x * Uᴴ)ᴴ * (U * diagonal (fun i => (p i : ℂ)) * Uᴴ)).trace = (xᴴ * (Vᴴ * U * diagonal (fun i => (p i : ℂ)))).trace := by
    rw [show (V * x * Uᴴ)ᴴ * (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) = U * (xᴴ * (Vᴴ * U * diagonal (fun i => (p i : ℂ)))) * Uᴴ by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h2 : ((V * x * Uᴴ)ᴴ * (V * diagonal (fun i => (q i : ℂ)) * Vᴴ) * (V * x * Uᴴ)).trace = (xᴴ * (diagonal (fun i => (q i : ℂ)) * x)).trace := by
    rw [show (V * x * Uᴴ)ᴴ * (V * diagonal (fun i => (q i : ℂ)) * Vᴴ) * (V * x * Uᴴ) =
        U * (xᴴ * ((Vᴴ * V) * (diagonal (fun i => (q i : ℂ)) * ((Vᴴ * V) * x)))) * Uᴴ by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, hV, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul]
  have h3 : ((V * x * Uᴴ) * (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) * (V * x * Uᴴ)ᴴ).trace = (x * diagonal (fun i => (p i : ℂ)) * xᴴ).trace := by
    rw [show (V * x * Uᴴ) * (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) * (V * x * Uᴴ)ᴴ =
        V * (x * ((Uᴴ * U) * (diagonal (fun i => (p i : ℂ)) * ((Uᴴ * U) * xᴴ)))) * Vᴴ by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, hV, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [ecForm, h1, h2, h3, ec_trace_a, ec_trace_b, ec_trace_c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- the relative entropy in coordinates -/
lemma ec_relEnt_coord (U V : Matrix n n ℂ) (p q : n → ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) :
    relEnt (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) (V * diagonal (fun i => (q i : ℂ)) * Vᴴ) =
        ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * (p i * (Real.log (p i) - Real.log (q j))) ∧
      (U * diagonal (fun i => (p i : ℂ)) * Uᴴ).trace.re = ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * p i := by
  have hd : ∀ d : n → ℝ, (diagonal fun i => (d i : ℂ)).IsHermitian := fun d => by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    ext i
    simp
  -- the trace of `U diag p U†` with weights
  have key : ∀ r : n → ℝ, (U * diagonal (fun i => (r i : ℂ)) * Uᴴ).trace.re = ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * r i := by
    intro r
    rw [← ec_trace_c]
    rw [show Vᴴ * U * diagonal (fun i => (r i : ℂ)) * (Vᴴ * U)ᴴ = Vᴴ * (U * diagonal (fun i => (r i : ℂ)) * Uᴴ) * V by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]]
    rw [trace_mul_comm (Vᴴ * _) V, ← Matrix.mul_assoc, hV', Matrix.one_mul]
  refine ⟨?_, key p⟩
  have h1 : (U * diagonal (fun i => (p i : ℂ)) * Uᴴ * (U * diagonal (fun i => ((Real.log (p i) : ℝ) : ℂ)) * Uᴴ)).trace.re =
      ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * (p i * Real.log (p i)) := by
    rw [← key fun i => p i * Real.log (p i)]
    rw [show U * diagonal (fun i => (p i : ℂ)) * Uᴴ * (U * diagonal (fun i => ((Real.log (p i) : ℝ) : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => (p i : ℂ)) * ((Uᴴ * U) * diagonal (fun i => ((Real.log (p i) : ℝ) : ℂ)))) * Uᴴ by
      simp only [Matrix.mul_assoc]]
    rw [hU, Matrix.one_mul, diagonal_mul_diagonal]
    simp only [Complex.ofReal_mul]
  have h2 : (U * diagonal (fun i => (p i : ℂ)) * Uᴴ * (V * diagonal (fun i => ((Real.log (q i) : ℝ) : ℂ)) * Vᴴ)).trace.re =
      ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * (p i * Real.log (q j)) := by
    rw [show U * diagonal (fun i => (p i : ℂ)) * Uᴴ * (V * diagonal (fun i => ((Real.log (q i) : ℝ) : ℂ)) * Vᴴ) =
        U * (diagonal (fun i => (p i : ℂ)) * ((Vᴴ * U)ᴴ * (diagonal (fun i => ((Real.log (q i) : ℝ) : ℂ)) * Vᴴ))) by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]]
    rw [trace_mul_comm]
    rw [show diagonal (fun i => (p i : ℂ)) * ((Vᴴ * U)ᴴ * (diagonal (fun i => ((Real.log (q i) : ℝ) : ℂ)) * Vᴴ)) * U =
        diagonal (fun i => (p i : ℂ)) * ((Vᴴ * U)ᴴ * (diagonal (fun i => ((Real.log (q i) : ℝ) : ℂ)) * (Vᴴ * U))) by
      simp only [Matrix.mul_assoc]]
    generalize Vᴴ * U = c
    rw [Finset.sum_comm]
    simp only [trace, diag_apply, diagonal_mul, mul_apply (M := cᴴ), conjTranspose_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    ring
  rw [relEnt, matLog_conj _ _ hU (hd p), matLog_conj _ _ hV (hd q), matLog_diagonal, matLog_diagonal, Matrix.mul_sub, trace_sub, Complex.sub_re, h1, h2,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- the scalar limit `ln (q + T p) - ln q - ln (1 + T) → ln p - ln q` -/
lemma ec_scalar_lim (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun T : ℝ => p * (Real.log (q + T * p) - Real.log q) - p * Real.log (1 + T)) atTop (𝓝 (p * (Real.log p - Real.log q))) := by
  have h1 : Tendsto (fun T : ℝ => p + (q - p) * (1 + T)⁻¹) atTop (𝓝 (p + (q - p) * 0)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul (q - p)).const_add p
  rw [mul_zero, add_zero] at h1
  have h2 := ((h1.log hp.ne').sub_const (Real.log q)).const_mul p
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have h3 : (0 : ℝ) < 1 + T := by linarith
  have h4 : 0 < q + T * p := by positivity
  have h5 : p + (q - p) * (1 + T)⁻¹ = (q + T * p) / (1 + T) := by
    field_simp
    ring
  rw [h5, Real.log_div h4.ne' h3.ne']
  ring

/-- **The relative entropy from the form:** it is the limit of `f(T) - Tr ρ ln (1 + T)`, and `f'(t)` is the maximum of the form. -/
lemma ec_repr (ρ τ : Matrix n n ℂ) (hρ : ρ.PosDef) (hτ : τ.PosDef) : ∃ f F : ℝ → ℝ, f 0 = 0 ∧ (∀ t, 0 ≤ t → HasDerivAt f (F t) t) ∧
    (∀ t, 0 ≤ t → ∀ X, ecForm t ρ τ X ≤ F t) ∧ (∀ t, 0 ≤ t → ∃ X, ecForm t ρ τ X = F t) ∧
    Tendsto (fun T => f T - ρ.trace.re * Real.log (1 + T)) atTop (𝓝 (relEnt ρ τ)) := by
  obtain ⟨U, p, hU, hU', hp, rfl⟩ := ec_diag ρ hρ
  obtain ⟨V, q, hV, hV', hq, rfl⟩ := ec_diag τ hτ
  obtain ⟨hD, hT⟩ := ec_relEnt_coord U V p q hU hV hV'
  have hpos : ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 < q j + t * p i := fun t ht i j => add_pos_of_pos_of_nonneg (hq j) (mul_nonneg ht (hp i).le)
  refine ⟨fun T => ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * (p i * (Real.log (q j + T * p i) - Real.log (q j))),
    fun t => ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * (p i * (p i / (q j + t * p i))), by simp, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun T : ℝ => q j + T * p i) (p i) t := by simpa using ((hasDerivAt_id t).mul_const (p i)).const_add (q j)
    exact (((h1.log (hpos t ht i j).ne').sub_const _).const_mul _).const_mul _
  · intro t ht X
    have hX : X = V * (Vᴴ * X * U) * Uᴴ := by
      rw [show V * (Vᴴ * X * U) * Uᴴ = (V * Vᴴ) * X * (U * Uᴴ) by simp only [Matrix.mul_assoc], hV', hU', Matrix.one_mul, Matrix.mul_one]
    rw [hX, ec_form_coord U V _ p q hU hV]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ec_scalar _ _ _ _ (hpos t ht i j)
  · intro t ht
    refine ⟨V * (Matrix.of fun j i => ((p i / (q j + t * p i) : ℝ) : ℂ) * (Vᴴ * U) j i) * Uᴴ, ?_⟩
    rw [ec_form_coord U V _ p q hU hV]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ec_scalar_eq _ _ _ (hpos t ht i j)
  · rw [hD, hT]
    have h1 : Tendsto (fun T : ℝ => ∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) *
        (p i * (Real.log (q j + T * p i) - Real.log (q j)) - p i * Real.log (1 + T))) atTop
        (𝓝 (∑ j, ∑ i, Complex.normSq ((Vᴴ * U) j i) * (p i * (Real.log (p i) - Real.log (q j))))) :=
      tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => (ec_scalar_lim _ _ (hp i) (hq j)).const_mul _
    refine h1.congr fun T => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **The core:** when each value of the form of `(ρ', τ')` is at most a weighted sum of values of the forms of `(ρ_i, τ_i)`, and the traces
agree, then the relative entropies obey the same inequality. -/
lemma ec_core {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ρ τ : ι → Matrix n n ℂ) (hρ : ∀ i ∈ s, (ρ i).PosDef)
    (hτ : ∀ i ∈ s, (τ i).PosDef) (ρ' τ' : Matrix a a ℂ) (hρ' : ρ'.PosDef) (hτ' : τ'.PosDef) (htr : ρ'.trace.re = ∑ i ∈ s, w i * (ρ i).trace.re)
    (h : ∀ t, 0 ≤ t → ∀ Y, ∃ X : ι → Matrix n n ℂ, ecForm t ρ' τ' Y ≤ ∑ i ∈ s, w i * ecForm t (ρ i) (τ i) (X i)) :
    relEnt ρ' τ' ≤ ∑ i ∈ s, w i * relEnt (ρ i) (τ i) := by
  classical
  obtain ⟨g, G, hg0, hg1, -, hg3, hg4⟩ := ec_repr ρ' τ' hρ' hτ'
  have hrep : ∀ i, ∃ f F : ℝ → ℝ, i ∈ s → (f 0 = 0 ∧ (∀ t, 0 ≤ t → HasDerivAt f (F t) t) ∧
      (∀ t, 0 ≤ t → ∀ X, ecForm t (ρ i) (τ i) X ≤ F t) ∧
      Tendsto (fun T => f T - (ρ i).trace.re * Real.log (1 + T)) atTop (𝓝 (relEnt (ρ i) (τ i)))) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨f, F, h0, h1, h2, -, h4⟩ := ec_repr (ρ i) (τ i) (hρ i hi) (hτ i hi)
      exact ⟨f, F, fun _ => ⟨h0, h1, h2, h4⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose f F hf using hrep
  -- the derivative of the difference is nonnegative
  have hder : ∀ t, 0 ≤ t → HasDerivAt (fun T => (∑ i ∈ s, w i * f i T) - g T) ((∑ i ∈ s, w i * F i t) - G t) t := fun t ht =>
    (HasDerivAt.fun_sum fun i hi => ((hf i hi).2.1 t ht).const_mul (w i)).sub (hg1 t ht)
  have hnn : ∀ t, 0 ≤ t → 0 ≤ (∑ i ∈ s, w i * F i t) - G t := by
    intro t ht
    obtain ⟨Y, hY⟩ := hg3 t ht
    obtain ⟨X, hX⟩ := h t ht Y
    rw [hY] at hX
    exact sub_nonneg.2 (hX.trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((hf i hi).2.2.1 t ht (X i)) (hw i hi)))
  have hmono : MonotoneOn (fun T => (∑ i ∈ s, w i * f i T) - g T) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t ht => (hder t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hder t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hder t (le_of_lt ht)).deriv]
      exact hnn t (le_of_lt ht)
  have hle : ∀ T, 0 ≤ T → g T ≤ ∑ i ∈ s, w i * f i T := by
    intro T hT
    have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
    have h2 : ∑ i ∈ s, w i * f i 0 = 0 := Finset.sum_eq_zero fun i hi => by rw [(hf i hi).1, mul_zero]
    simp only [h2, hg0] at h1
    linarith
  have hlim : Tendsto (fun T => ∑ i ∈ s, w i * (f i T - (ρ i).trace.re * Real.log (1 + T))) atTop (𝓝 (∑ i ∈ s, w i * relEnt (ρ i) (τ i))) :=
    tendsto_finsetSum _ fun i hi => (hf i hi).2.2.2.const_mul _
  refine le_of_tendsto_of_tendsto hg4 hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have h1 : ∑ i ∈ s, w i * (f i T - (ρ i).trace.re * Real.log (1 + T)) = ∑ i ∈ s, w i * f i T - ρ'.trace.re * Real.log (1 + T) := by
    rw [htr, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  linarith [hle T hT]

omit [DecidableEq n] [DecidableEq a] in
/-- the trace of `Z σ Z†` is nonnegative -/
lemma ec_trace_nonneg (σ : Matrix n n ℂ) (hσ : σ.PosSemidef) (Z : Matrix a n ℂ) : 0 ≤ (Z * σ * Zᴴ).trace.re :=
  (Complex.nonneg_iff.1 (hσ.mul_mul_conjTranspose_same Z).trace_nonneg).1

omit [DecidableEq a] in
/-- **Kadison–Schwarz** under a trace: `Tr Φ†(Y) σ Φ†(Y)† ≤ Tr Y Φ(σ) Y†` -/
lemma ec_ks {κ : Type*} [Fintype κ] (K : κ → Matrix a n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (σ : Matrix n n ℂ) (hσ : σ.PosSemidef)
    (Y : Matrix a a ℂ) : ((∑ k, (K k)ᴴ * Y * K k) * σ * (∑ k, (K k)ᴴ * Y * K k)ᴴ).trace.re ≤ (Y * (∑ k, K k * σ * (K k)ᴴ) * Yᴴ).trace.re := by
  set X := ∑ k, (K k)ᴴ * Y * K k with hX
  have hXs : Xᴴ = ∑ k, (K k)ᴴ * Yᴴ * K k := by
    rw [hX, conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h0 : 0 ≤ ∑ k, ((Y * K k - K k * X) * σ * (Y * K k - K k * X)ᴴ).trace.re := Finset.sum_nonneg fun k _ => ec_trace_nonneg σ hσ _
  have h1 : ∑ k, ((Y * K k - K k * X) * σ * (Y * K k - K k * X)ᴴ).trace = (Y * (∑ k, K k * σ * (K k)ᴴ) * Yᴴ).trace - (X * σ * Xᴴ).trace := by
    have e : ∀ k, ((Y * K k - K k * X) * σ * (Y * K k - K k * X)ᴴ).trace = (Y * (K k * σ * (K k)ᴴ) * Yᴴ).trace
        - (((K k)ᴴ * Y * K k) * (σ * Xᴴ)).trace - ((X * σ) * ((K k)ᴴ * Yᴴ * K k)).trace + (((K k)ᴴ * K k) * (X * σ * Xᴴ)).trace := by
      intro k
      have e1 : (((K k)ᴴ * Y * K k) * (σ * Xᴴ)).trace = (Y * K k * σ * Xᴴ * (K k)ᴴ).trace := by
        rw [trace_mul_comm (Y * K k * σ * Xᴴ) (K k)ᴴ]
        simp only [Matrix.mul_assoc]
      have e2 : ((X * σ) * ((K k)ᴴ * Yᴴ * K k)).trace = (K k * X * σ * (K k)ᴴ * Yᴴ).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm _ (K k)]
        simp only [Matrix.mul_assoc]
      have e3 : (((K k)ᴴ * K k) * (X * σ * Xᴴ)).trace = (K k * X * σ * Xᴴ * (K k)ᴴ).trace := by
        rw [trace_mul_comm (K k * X * σ * Xᴴ) (K k)ᴴ]
        simp only [Matrix.mul_assoc]
      rw [e1, e2, e3]
      simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
      ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← trace_sum, ← trace_sum,
      ← trace_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hK, ← hXs, ← hX, Matrix.one_mul,
      ← Matrix.mul_assoc]
    ring
  rw [← Complex.re_sum, h1, Complex.sub_re] at h0
  linarith

omit [DecidableEq a] in
/-- the form does not grow under a channel in Kraus form: the value at `Y` is at most the value at `Φ†(Y)` before the channel -/
lemma ec_form_channel {κ : Type*} [Fintype κ] (K : κ → Matrix a n ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (ρ τ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hτ : τ.PosSemidef) (t : ℝ) (ht : 0 ≤ t) (Y : Matrix a a ℂ) :
    ecForm t (∑ k, K k * ρ * (K k)ᴴ) (∑ k, K k * τ * (K k)ᴴ) Y ≤ ecForm t ρ τ (∑ k, (K k)ᴴ * Y * K k) := by
  have hXs : (∑ k, (K k)ᴴ * Y * K k)ᴴ = ∑ k, (K k)ᴴ * Yᴴ * K k := by
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h1 := ec_ks K hK ρ hρ Y
  have h2 := ec_ks K hK τ hτ Yᴴ
  rw [← hXs, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h2
  have h3 : (Yᴴ * ∑ k, K k * ρ * (K k)ᴴ).trace = ((∑ k, (K k)ᴴ * Y * K k)ᴴ * ρ).trace := by
    rw [hXs, Finset.mul_sum, Finset.sum_mul, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [ecForm, ecForm, h3]
  have h4 := mul_le_mul_of_nonneg_left h1 ht
  linarith

/-- the relative entropy is jointly convex, for matrices of full rank and weights that are not negative -/
lemma ec_convex {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ρ τ : ι → Matrix n n ℂ) (hρ : ∀ i ∈ s, (ρ i).PosDef)
    (hτ : ∀ i ∈ s, (τ i).PosDef) (hρ' : (∑ i ∈ s, (w i : ℂ) • ρ i).PosDef) (hτ' : (∑ i ∈ s, (w i : ℂ) • τ i).PosDef) :
    relEnt (∑ i ∈ s, (w i : ℂ) • ρ i) (∑ i ∈ s, (w i : ℂ) • τ i) ≤ ∑ i ∈ s, w i * relEnt (ρ i) (τ i) := by
  refine ec_core s w hw ρ τ hρ hτ _ _ hρ' hτ' ?_ fun t _ Y => ⟨fun _ => Y, le_of_eq ?_⟩
  · simp [trace_sum, Complex.re_sum, trace_smul]
  · simp only [ecForm, Finset.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end MemoryThermodynamics
