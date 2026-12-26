-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics.Entropy.Basic.Spectral

/-!
# Klein's inequality in coordinates

With `ρ = U diag(p) U†`, `τ = V diag(q) V†` and `M = U† V` the relative entropy is `Σ |M_ij|² (p_i ln p_i - p_i ln q_j)`.
-/

public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace MemoryThermodynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the relative entropy in the eigenbases of the two matrices, when the traces agree -/
lemma eb_relEnt_diag (U V : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (p q : n → ℝ) (h : ∑ i, p i = ∑ i, q i) :
    relEnt (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) (V * diagonal (fun i => (q i : ℂ)) * Vᴴ) =
      ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (p i * Real.log (p i) - p i * Real.log (q j) - p i + q j) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hM : (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV', Matrix.mul_one, hU]
  have hM' : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := mul_eq_one_comm.mp hM
  have e1 : ∀ x : n → ℝ, ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * x i = ∑ i, x i := fun x =>
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, eb_row_sum _ hM, one_mul]
  have e2 : ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * q j = ∑ i, q i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, eb_col_sum _ hM', one_mul]
  rw [relEnt, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, eb_matLog_diag U hU, eb_matLog_diag V hV, eb_trace_mul_diag U V,
    eb_mul_diag U hU, eb_trace_diag U hU, Complex.re_sum]
  have e3 : ∑ i, ((p i : ℂ) * ((Real.log (p i) : ℝ) : ℂ)).re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (p i * Real.log (p i)) := by
    rw [e1 fun i => p i * Real.log (p i)]
    exact Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e3]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1 p, e2, h]
  ring

/-- Klein's inequality and its equality case for `U diag(p) U†` and `V diag(q) V†` -/
lemma eb_klein_diag (U V : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (p q : n → ℝ) (h : ∑ i, p i = ∑ i, q i)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    0 ≤ relEnt (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) (V * diagonal (fun i => (q i : ℂ)) * Vᴴ) ∧
      (relEnt (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) (V * diagonal (fun i => (q i : ℂ)) * Vᴴ) = 0 →
        U * diagonal (fun i => (p i : ℂ)) * Uᴴ = V * diagonal (fun i => (q i : ℂ)) * Vᴴ) := by
  have hpos : ∀ i j, 0 ≤ Complex.normSq ((Uᴴ * V) i j) * (p i * Real.log (p i) - p i * Real.log (q j) - p i + q j) := fun i j =>
    mul_nonneg (Complex.normSq_nonneg _) (eb_scalar_klein (p i) (q j) (hp i) (hq j)).1
  rw [eb_relEnt_diag U V hU hV p q h]
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpos i j, fun h0 => ?_⟩
  have hterm : ∀ i j, Complex.normSq ((Uᴴ * V) i j) * (p i * Real.log (p i) - p i * Real.log (q j) - p i + q j) = 0 := fun i j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpos i j).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpos i j).mp h0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hcomm : diagonal (fun i => (p i : ℂ)) * (Uᴴ * V) = Uᴴ * V * diagonal (fun i => (q i : ℂ)) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    rcases mul_eq_zero.mp (hterm i j) with h1 | h1
    · rw [Complex.normSq_eq_zero.mp h1]; simp
    · rw [(eb_scalar_klein (p i) (q j) (hp i) (hq j)).2 h1, mul_comm]
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  calc U * diagonal (fun i => (p i : ℂ)) * Uᴴ = U * (diagonal (fun i => (p i : ℂ)) * (Uᴴ * V)) * Vᴴ := by
        simp only [Matrix.mul_assoc]; rw [hV', Matrix.mul_one]
    _ = (U * Uᴴ) * V * diagonal (fun i => (q i : ℂ)) * Vᴴ := by rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU', Matrix.one_mul]

/-- Klein's inequality and its equality case -/
lemma eb_klein (ρ τ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hτ : τ.PosDef) (h : ρ.trace = τ.trace) :
    0 ≤ relEnt ρ τ ∧ (relEnt ρ τ = 0 → ρ = τ) := by
  obtain ⟨U, hU, eU⟩ := eb_exists_diag ρ hρ.isHermitian
  obtain ⟨V, hV, eV⟩ := eb_exists_diag τ hτ.isHermitian
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i = ∑ i, hτ.isHermitian.eigenvalues i := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, Complex.ofReal_sum, ← eb_trace_diag U hU, ← eb_trace_diag V hV, ← eU, ← eV, h]
  have := eb_klein_diag U V hU hV _ _ hsum hρ.eigenvalues_nonneg hτ.eigenvalues_pos
  rwa [← eU, ← eV] at this

end MemoryThermodynamics
