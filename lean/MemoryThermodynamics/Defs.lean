-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Definitions

All definitions that the main statements use.

The definitions make sense for all matrices, linear maps and real parameters. Their physical names are right for states, for GKLS generators
with the invariant state `σ`, and for rates that are not negative.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MemoryThermodynamics

/-! ## States, entropies and generators on a finite system -/

section General
variable {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]

/-- A state: a positive semidefinite matrix with trace one. -/
structure IsState (ρ : Matrix n n ℂ) : Prop where
  pos : ρ.PosSemidef
  trace_one : ρ.trace = 1

/-- A state of full rank. -/
structure IsFullState (ρ : Matrix n n ℂ) : Prop where
  pos : ρ.PosDef
  trace_one : ρ.trace = 1

/-- The natural logarithm of a positive semidefinite matrix, with `ln 0 = 0` on the kernel. -/
noncomputable def matLog (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log A

/-- The von Neumann entropy `S(ρ) = -Tr ρ ln ρ`. -/
noncomputable def entropy (ρ : Matrix n n ℂ) : ℝ := -(ρ * matLog ρ).trace.re

/-- `Tr ρ (ln ρ - ln τ)`, the relative entropy when `τ` has full rank. -/
noncomputable def relEnt (ρ τ : Matrix n n ℂ) : ℝ := (ρ * (matLog ρ - matLog τ)).trace.re

open Classical in
/-- The Umegaki relative entropy `D(ρ ‖ τ)`, which is `+∞` unless the support of `ρ` lies in the support of `τ`. -/
noncomputable def relEntropy (ρ τ : Matrix n n ℂ) : EReal :=
  if ∀ v, τ *ᵥ v = 0 → ρ *ᵥ v = 0 then (relEnt ρ τ : EReal) else ⊤

/-- The Gibbs state `e^{-βH} / Tr e^{-βH}`. -/
noncomputable def gibbs (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  (cfc (fun x : ℝ => Real.exp (-β * x)) H).trace⁻¹ • cfc (fun x : ℝ => Real.exp (-β * x)) H

/-- The dissipator `𝓓[L](ρ) = L ρ L† - (L† L ρ + ρ L† L) / 2`. -/
noncomputable def dissipator (L : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  LinearMap.mulLeft ℂ L ∘ₗ LinearMap.mulRight ℂ Lᴴ
    - (2⁻¹ : ℂ) • (LinearMap.mulLeft ℂ (Lᴴ * L) + LinearMap.mulRight ℂ (Lᴴ * L))

/-- A GKLS generator: `𝓛(ρ) = -i[H, ρ] + Σ_k 𝓓[L_k](ρ)` with a Hermitian `H` and finitely many jump operators. -/
def IsGKLS (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ (H : Matrix n n ℂ) (m : ℕ) (L : Fin m → Matrix n n ℂ), H.IsHermitian ∧
    ∀ ρ, 𝓛 ρ = -Complex.I • (H * ρ - ρ * H) + ∑ k, dissipator (L k) ρ

/-- The trace expression `-Tr 𝓛(ρ) (ln ρ - ln σ)`, defined for every linear map `𝓛`. It is the entropy production rate of the paper if `𝓛` is a
GKLS generator with the invariant state `σ`, and `ρ` and `σ` are states of full rank (`spohn`). For other linear maps it is only this number. The
theorems with a recovery use a sum of such numbers and assume only its sign. Without full rank the number has no meaning. -/
noncomputable def entProd (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (σ ρ : Matrix n n ℂ) : ℝ :=
  -(𝓛 ρ * (matLog ρ - matLog σ)).trace.re

/-- The curve `ρ_t` solves `dρ/dt = 𝓛(ρ)`, entry by entry. So `ρ_t = e^{t𝓛}(ρ_0)`. -/
def IsEvolution (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ → Matrix n n ℂ) : Prop :=
  ∀ t x y, HasDerivAt (fun s => ρ s x y) (𝓛 (ρ t) x y) t

/-- The linear map `𝓛 ⊗ id` on a system with an ancilla. -/
def ampl (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (n × a) (n × a) ℂ →ₗ[ℂ] Matrix (n × a) (n × a) ℂ where
  toFun ρ := .of fun x y => 𝓛 (.of fun i j => ρ (i, x.2) (j, y.2)) x.1 y.1
  map_add' ρ τ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_add (.of fun i j => ρ (i, x.2) (j, y.2)) (.of fun i j => τ (i, x.2) (j, y.2))) x.1) y.1
  map_smul' c ρ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_smul c (.of fun i j => ρ (i, x.2) (j, y.2))) x.1) y.1

/-- The reduced state of the first system. -/
def traceSnd (ρ : Matrix (n × a) (n × a) ℂ) : Matrix n n ℂ := .of fun i j => ∑ x, ρ (i, x) (j, x)
/-- The reduced state of the second system. -/
def traceFst (ρ : Matrix (n × a) (n × a) ℂ) : Matrix a a ℂ := .of fun x y => ∑ i, ρ (i, x) (i, y)

/-- The mutual information `I = S(ρ_1) + S(ρ_2) - S(ρ_12)`. -/
noncomputable def mutualInfo (ρ : Matrix (n × a) (n × a) ℂ) : ℝ := entropy (traceSnd ρ) + entropy (traceFst ρ) - entropy ρ

/-- The linear map `id ⊗ 𝓛` on the second system. -/
def amplSnd (𝓛 : Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ) : Matrix (n × a) (n × a) ℂ →ₗ[ℂ] Matrix (n × a) (n × a) ℂ where
  toFun ρ := .of fun x y => 𝓛 (.of fun i j => ρ (x.1, i) (y.1, j)) x.2 y.2
  map_add' ρ τ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_add (.of fun i j => ρ (x.1, i) (y.1, j)) (.of fun i j => τ (x.1, i) (y.1, j))) x.2) y.2
  map_smul' c ρ := by
    ext x y
    exact congrFun (congrFun (𝓛.map_smul c (.of fun i j => ρ (x.1, i) (y.1, j))) x.2) y.2

/-- The Hamiltonian part `-i[H, ρ]`. -/
noncomputable def commutator (H : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  -Complex.I • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)

/-- For a state of system, reference and ancilla: the reduced state of system and ancilla. -/
def dropRef {r : Type*} [Fintype r] (ρ : Matrix (n × r × a) (n × r × a) ℂ) : Matrix (n × a) (n × a) ℂ :=
  .of fun x y => ∑ k, ρ (x.1, k, x.2) (y.1, k, y.2)
/-- For a state of system, reference and ancilla: the reduced state of system and reference. -/
def dropAnc {r : Type*} (ρ : Matrix (n × r × a) (n × r × a) ℂ) : Matrix (n × r) (n × r) ℂ :=
  .of fun x y => ∑ k, ρ (x.1, x.2, k) (y.1, y.2, k)

/-- The modified logarithmic Sobolev inequality (MLSI) with the constant `α`, in the form `2 α D(ρ ‖ σ) ≤ entProd 𝓛 σ ρ` for all states `ρ` of full
rank. That `𝓛` is a GKLS generator with the invariant state `σ`, and that `α` is positive, stands as a hypothesis in the theorems that need it. -/
def IsMLSI (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix n n ℂ) (α : ℝ) : Prop :=
  ∀ ρ, IsFullState ρ → 2 * α * relEnt ρ σ ≤ entProd 𝓛 σ ρ

/-- The complete inequality (CLSI): the same for `𝓛 ⊗ id` with every finite reference system, relative to `σ ⊗ ρ_R`. -/
def IsCLSI (𝓛 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix n n ℂ) (α : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ : Matrix (n × Fin r) (n × Fin r) ℂ), IsFullState ρ →
    2 * α * relEnt ρ (σ ⊗ₖ traceFst ρ) ≤ entProd (ampl 𝓛) (σ ⊗ₖ traceFst ρ) ρ

/-- The trace norm of a Hermitian matrix. -/
noncomputable def traceNorm (A : Matrix n n ℂ) : ℝ := (cfc (fun x : ℝ => |x|) A).trace.re

end General

/-! ## Qubits, local noise -/

/-- Operators on `N` qubits, as matrices in the computational basis. -/
abbrev Op (N : ℕ) : Type := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

section Qubits
variable {N : ℕ}

/-- The basis state with the value `b` at the site `i` and the values `x` at the other sites. -/
def extend (i : Fin N) (b : Fin 2) (x : {j // j ≠ i} → Fin 2) : Fin N → Fin 2 := (Equiv.funSplitAt i (Fin 2)).symm (b, x)

/-- The reduced state `ρ_{Q∖i}` of all qubits but `i`. -/
def dropSite (i : Fin N) (ρ : Op N) : Matrix ({j // j ≠ i} → Fin 2) ({j // j ≠ i} → Fin 2) ℂ :=
  .of fun x y => ∑ b, ρ (extend i b x) (extend i b y)

/-- The reduced state `ρ_i` of the qubit `i`. -/
def marginal (i : Fin N) (ρ : Op N) : Matrix (Fin 2) (Fin 2) ℂ := .of fun b c => ∑ x, ρ (extend i b x) (extend i c x)

/-- The conditional entropy `S(i | Q∖i) = S(ρ) - S(ρ_{Q∖i})`. -/
noncomputable def condEntropy (i : Fin N) (ρ : Op N) : ℝ := entropy ρ - entropy (dropSite i ρ)

/-- The one-qubit operator `A` at the site `i`. -/
def siteOp (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) : Op N := .of fun x y => if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

/-- The reset `Φ_i(ρ) = σ ⊗ ρ_{Q∖i}` of the qubit `i`. -/
def reset (i : Fin N) (σ : Matrix (Fin 2) (Fin 2) ℂ) : Op N →ₗ[ℂ] Op N where
  toFun ρ := .of fun x y => σ (x i) (y i) * dropSite i ρ (fun j => x j) (fun j => y j)
  map_add' ρ τ := by ext x y; simp [dropSite, Finset.sum_add_distrib, mul_add]
  map_smul' c ρ := by
    ext x y; simp only [dropSite, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [← Finset.mul_sum]; ring

/-- Local reset noise `Σ_i γ_i (Φ_i - id)`. -/
noncomputable def resetNoise (γ : Fin N → ℝ) (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : Op N →ₗ[ℂ] Op N :=
  ∑ i, (γ i : ℂ) • (reset i (σ i) - LinearMap.id)

/-- The product operator `σ_1 ⊗ … ⊗ σ_N`. -/
def productOp (σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : Op N := .of fun x y => ∏ i, σ i (x i) (y i)

/-- The Pauli matrices `1, X, Y, Z`. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The Pauli operator `X`, `Y` or `Z` (`α = 0, 1, 2`) at the site `i`. -/
def pauliAt (i : Fin N) (α : Fin 3) : Op N := siteOp i (pauli α.succ)

/-- Local Pauli noise `Σ_i Σ_α γ_{i,α} (σ_i^α ρ σ_i^α - ρ)`. -/
noncomputable def pauliNoise (γ : Fin N → Fin 3 → ℝ) : Op N →ₗ[ℂ] Op N :=
  ∑ i, ∑ α, (γ i α : ℂ) • (LinearMap.mulLeft ℂ (pauliAt i α) ∘ₗ LinearMap.mulRight ℂ (pauliAt i α) - LinearMap.id)

/-- The maximally mixed state. -/
noncomputable def maxMixed (N : ℕ) : Op N := (2 ^ N : ℂ)⁻¹ • 1

/-- The forward-divergence part `Σ_i γ (ln 2 - S(i | Q∖i))` of the entropy production of depolarizing noise. For states of full rank
`depolarizing_split` gives both parts. This number is also defined for states without full rank, where the entropy production can be infinite. -/
noncomputable def entanglementPart (γ : ℝ) (ρ : Op N) : ℝ := γ * ∑ i, (Real.log 2 - condEntropy i ρ)

/-- A fully separable state: a convex combination of product states of all qubits. -/
def IsSeparable (ρ : Op N) : Prop := ρ ∈ convexHull ℝ {τ : Op N | ∃ σ : Fin N → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, IsState (σ i)) ∧ τ = productOp σ}

/-- The lowering operator `σ^- = |0⟩⟨1|`. -/
def lowering : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Generalized amplitude damping `Σ_i (γ_↓ 𝓓[σ_i^-] + γ_↑ 𝓓[σ_i^+])`. -/
noncomputable def dampingNoise (down up : ℝ) : Op N →ₗ[ℂ] Op N :=
  ∑ i, ((down : ℂ) • dissipator (siteOp i lowering) + (up : ℂ) • dissipator (siteOp i loweringᴴ))

/-- The total excitation `Σ_i |1⟩⟨1|_i`. -/
def excitation : Op N := ∑ i, siteOp i !![0, 0; 0, 1]

end Qubits

/-! ## Codes -/

section Codes
variable {N m : ℕ}

/-- The projector onto a code space of any dimension at least one. -/
structure IsCode (P : Op N) : Prop where
  hermitian : P.IsHermitian
  idem : P * P = P
  ne_zero : P ≠ 0

/-- Distance at least two, by the Knill–Laflamme condition: `P E P = c P` for every operator `E` on one qubit.
For a code space of dimension one this always holds. -/
def DistTwo (P : Op N) : Prop := ∀ (i : Fin N) (E : Matrix (Fin 2) (Fin 2) ℂ), ∃ c : ℂ, P * siteOp i E * P = c • P

/-- A logical state of the code with the projector `P`, pure or mixed. -/
def IsLogical (P ρ : Op N) : Prop := IsState ρ ∧ P * ρ * P = ρ

/-- A Pauli string `σ_{p 1} ⊗ … ⊗ σ_{p N}`. -/
def pauliString (p : Fin N → Fin 4) : Op N := productOp fun i => pauli (p i)

/-- Stabilizer checks: `m` commuting Pauli strings with signs. -/
structure Checks (N m : ℕ) where
  letters : Fin m → Fin N → Fin 4
  sign : Fin m → ℤˣ
  commute : ∀ a b, pauliString (letters a) * pauliString (letters b) = pauliString (letters b) * pauliString (letters a)

namespace Checks
variable (S : Checks N m)

/-- The check `S_a`. -/
def check (a : Fin m) : Op N := ((S.sign a : ℤ) : ℂ) • pauliString (S.letters a)

/-- The product of the checks in `A`, in the order of their numbers. These products are the stabilizer group. -/
def elem (A : Finset (Fin m)) : Op N := ((List.finRange m).map fun a => if a ∈ A then S.check a else 1).prod

/-- The projector `Π_s = ∏_a (1 + (-1)^{s_a} S_a) / 2` onto the sector with the syndrome `s`. -/
noncomputable def sector (s : Fin m → ZMod 2) : Op N :=
  ((List.finRange m).map fun a => (2⁻¹ : ℂ) • (1 + (-1 : ℂ) ^ (s a).val • S.check a)).prod

open Classical in
/-- The syndrome `s(i, α)` that the Pauli operator `σ_i^α` triggers: 1 at the checks that anticommute with it. -/
noncomputable def triggered (i : Fin N) (α : Fin 3) : Fin m → ZMod 2 :=
  fun a => if pauliAt i α * S.check a = S.check a * pauliAt i α then 0 else 1

/-- The population `p_s = Tr Π_s ρ` of a sector. -/
noncomputable def pop (ρ : Op N) (s : Fin m → ZMod 2) : ℝ := (S.sector s * ρ).trace.re

/-- The defect probability `p_a = Tr ρ (1 - S_a) / 2` of a check. -/
noncomputable def defect (ρ : Op N) (a : Fin m) : ℝ := (ρ * ((2⁻¹ : ℂ) • (1 - S.check a))).trace.re

/-- The stabilizer group contains no Pauli operator of weight one, with either sign. -/
def NoWeightOne : Prop := ∀ (A : Finset (Fin m)) (i : Fin N) (α : Fin 3), S.elem A ≠ pauliAt i α ∧ S.elem A ≠ -pauliAt i α

/-- The checks are independent: no product of some of them is `1` or `-1`. -/
def Independent : Prop := ∀ A : Finset (Fin m), A.Nonempty → S.elem A ≠ 1 ∧ S.elem A ≠ -1

/-- The Hamiltonian `H₀ = -Σ_a J_a S_a`. -/
noncomputable def hamiltonian (J : Fin m → ℝ) : Op N := -∑ a, (J a : ℂ) • S.check a

/-- The joint distribution of the outcomes of the checks in `A`: the probability that check `a` has the outcome `t a` for all `a ∈ A`. -/
noncomputable def outcomes (ρ : Op N) (A : Finset (Fin m)) (t : A → ZMod 2) : ℝ :=
  ∑ s : Fin m → ZMod 2, if ∀ a : A, s a = t a then S.pop ρ s else 0

/-- An orthonormal basis of common eigenvectors of the checks that every one-qubit Pauli operator permutes up to phases: the columns of
`U`. The column `j` has the syndrome `syn j`, and `σ_i^α` maps it to the column `perm i α j`. The common eigenvectors of a maximal set of
commuting Pauli strings that contains the checks are such a basis. For checks made of `Z` this is `classical_eigenBasis`; for other codes the
basis is a hypothesis of the theorems that use it. -/
structure EigenBasis where
  U : Op N
  unitary : Uᴴ * U = 1
  syn : (Fin N → Fin 2) → Fin m → ZMod 2
  mem_sector : ∀ j, S.sector (syn j) *ᵥ (fun x => U x j) = fun x => U x j
  perm : Fin N → Fin 3 → (Fin N → Fin 2) → Fin N → Fin 2
  phase : Fin N → Fin 3 → (Fin N → Fin 2) → ℂ
  pauli_map : ∀ i α j, pauliAt i α *ᵥ (fun x => U x j) = phase i α j • fun x => U x (perm i α j)

/-- The matrix that is diagonal in an eigenbasis with the numbers `w`. It is a state if they are not negative and sum to one. -/
noncomputable def EigenBasis.state {S : Checks N m} (B : S.EigenBasis) (w : (Fin N → Fin 2) → ℝ) : Op N :=
  B.U * diagonal (fun j => (w j : ℂ)) * B.Uᴴ

end Checks

end Codes

/-! ## Divergences of probabilities, syndrome-reset cooling -/

/-- The Kullback–Leibler divergence of two distributions on a finite set. It is the usual divergence if `p i = 0` wherever `q i = 0`, and this
is so in all theorems below. -/
noncomputable def klDivergence {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- The binary divergence `p ln(p/q) + (1-p) ln((1-p)/(1-q))`, for `0 < q < 1`. -/
noncomputable def binaryKL (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- The function `f(x) = (1 - 2x) ln((1-x)/x)`, used for `0 < x < 1`. -/
noncomputable def checkCost (x : ℝ) : ℝ := (1 - 2 * x) * Real.log ((1 - x) / x)

/-- The net recovery current `J = Γ₊ p - Γ₋ p_C` with `Γ₋ = Γ₊ e^{-Δ}`. -/
noncomputable def coolingCurrent (Γ Δ pC p : ℝ) : ℝ := Γ * p - Γ * Real.exp (-Δ) * pC

/-- The entropy production of the classical transitions between the error sectors `p α` and the code space `pC`, for `Γ₊ > 0` and
positive populations. -/
noncomputable def populationEP {r : ℕ} (Γ Δ pC : ℝ) (p : Fin r → ℝ) : ℝ :=
  ∑ α, coolingCurrent Γ Δ pC (p α) * Real.log (Γ * p α / (Γ * Real.exp (-Δ) * pC))

/-- Syndrome sectors with paired reset jumps: orthogonal projections `Q s` that sum to one, the code space `Q c ≠ 0`, and for each of the `r`
cooled sectors `Q (e α)` a partial isometry `V α` from the code space onto it. -/
structure ResetModel (n : Type*) [Fintype n] [DecidableEq n] (r : ℕ) where
  k : ℕ
  Q : Fin k → Matrix n n ℂ
  hermitian : ∀ s, (Q s).IsHermitian
  mul : ∀ s t, Q s * Q t = if s = t then Q s else 0
  sum : ∑ s, Q s = 1
  c : Fin k
  code_ne_zero : Q c ≠ 0
  e : Fin r → Fin k
  e_injective : Function.Injective e
  e_ne : ∀ α, e α ≠ c
  V : Fin r → Matrix n n ℂ
  V_source : ∀ α, (V α)ᴴ * V α = Q c
  V_range : ∀ α, V α * (V α)ᴴ = Q (e α)

namespace ResetModel
variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} (M : ResetModel n r)

/-- The recovery `Σ_α (Γ₊ 𝓓[V_α†] + Γ₋ 𝓓[V_α])` with `Γ₋ = Γ₊ e^{-Δ}`. -/
noncomputable def recovery (Γ Δ : ℝ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ∑ α, ((Γ : ℂ) • dissipator (M.V α)ᴴ + ((Γ * Real.exp (-Δ) : ℝ) : ℂ) • dissipator (M.V α))

open Classical in
/-- An invariant state of the recovery: weight `e^{-Δ}` on the cooled sectors, `1` on the code space and the untouched sectors, normalized. -/
noncomputable def invariant (Δ : ℝ) : Matrix n n ℂ :=
  (∑ s, (if s ∈ Set.range M.e then ((Real.exp (-Δ) : ℝ) : ℂ) else 1) • M.Q s).trace⁻¹ •
    ∑ s, (if s ∈ Set.range M.e then ((Real.exp (-Δ) : ℝ) : ℂ) else 1) • M.Q s

/-- The pinching `𝓟(ρ) = Σ_s Q_s ρ Q_s`. -/
noncomputable def pinch (ρ : Matrix n n ℂ) : Matrix n n ℂ := ∑ s, M.Q s * ρ * M.Q s

/-- The population of the code space, and of a cooled sector. -/
noncomputable def popC (ρ : Matrix n n ℂ) : ℝ := (M.Q M.c * ρ).trace.re
noncomputable def popE (ρ : Matrix n n ℂ) (α : Fin r) : ℝ := (M.Q (M.e α) * ρ).trace.re

/-- The logical state of the code space, and the logical state of a cooled sector carried back to the code space. They are states if the
population of the sector is positive, as it is for `ρ` of full rank. -/
noncomputable def logicalC (ρ : Matrix n n ℂ) : Matrix n n ℂ := ((M.popC ρ : ℝ) : ℂ)⁻¹ • (M.Q M.c * ρ * M.Q M.c)
noncomputable def logicalE (ρ : Matrix n n ℂ) (α : Fin r) : Matrix n n ℂ := ((M.popE ρ α : ℝ) : ℂ)⁻¹ • ((M.V α)ᴴ * ρ * M.V α)

end ResetModel

end MemoryThermodynamics
