import Mathlib

/-!
# Definitions for "Ridge Lewis Weights for ℓp Subspace Approximation"

Everything a reader must inspect to trust the statements lives in this file.
Theorem numbers refer to the paper.
-/

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

/-- Euclidean space `ℝ^d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

abbrev Subspace (d : ℕ) := Submodule ℝ (Vec d)

variable {n d : ℕ}

/-- Matrix–vector product. -/
noncomputable def app (M : Mat d) (x : Vec d) : Vec d := Matrix.toEuclideanLin M x

/-- The quadratic form `xᵀ M x`. -/
noncomputable def quad (M : Mat d) (x : Vec d) : ℝ := ⟪x, app M x⟫

/-- `aᵀ M⁻¹ a`. -/
noncomputable def invQuad (M : Mat d) (a : Vec d) : ℝ := quad M⁻¹ a

/-- The rank-one matrix `c • a aᵀ`. -/
def outer (c : ℝ) (a : Vec d) : Mat d := c • Matrix.vecMulVec a.ofLp a.ofLp

/-- `∑ i, c i • a i a iᵀ`. -/
def gram (c : Fin n → ℝ) (a : Fin n → Vec d) : Mat d := ∑ i, outer (c i) (a i)

/-- `G + ρ I`. -/
def shift (G : Mat d) (ρ : ℝ) : Mat d := G + ρ • (1 : Mat d)

/-- The exponent `ϑ = 1 - 2/p`. -/
noncomputable def theta (p : ℝ) : ℝ := 1 - 2 / p

/-- The ridge `ρ = λ^(2/p)`. -/
noncomputable def rho (p lam : ℝ) : ℝ := lam ^ (2 / p)

/-- `max 1 (p/2)`. -/
noncomputable def bp (p : ℝ) : ℝ := max 1 (p / 2)

/-- `G(w) = ∑ i, w i ^ (1 - 2/p) • a i a iᵀ`. -/
noncomputable def G (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) : Mat d :=
  gram (fun i => w i ^ theta p) a

/-- `M(w) = G(w) + ρ I`. -/
noncomputable def M (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) : Mat d :=
  shift (G p a w) (rho p lam)

/-- `q i = a iᵀ M(w)⁻¹ a i`. -/
noncomputable def q (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  invQuad (M p lam a w) (a i)

/-- `τ i = w i ^ (1 - 2/p) * q i`. -/
noncomputable def tau (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i ^ theta p * q p lam a w i

/-- The mass `W = ∑ i, w i`. -/
def mass (w : Fin n → ℝ) : ℝ := ∑ i, w i

/-- `S(w) = ∑ i, τ i`. -/
noncomputable def S (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) : ℝ := ∑ i, tau p lam a w i

/-- Definition 1.1: ridge Lewis weights. -/
structure IsRLW (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  fixed : ∀ i, w i = q p lam a w i ^ (p / 2)

/-- Definition 2.2: `β`-one-sided ridge Lewis weights. -/
structure IsOneSided (p lam β : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  le : ∀ i, tau p lam a w i ≤ β * w i

/-- Standing hypotheses: `p ≥ 1`, `λ > 0`, nonzero rows. -/
structure Setting (p lam : ℝ) (a : Fin n → Vec d) : Prop where
  one_le : 1 ≤ p
  lam_pos : 0 < lam
  ne_zero : ∀ i, a i ≠ 0

/-- `Q_F x`, the component of `x` orthogonal to `F`. -/
noncomputable def resid (F : Subspace d) (x : Vec d) : Vec d := x - F.starProjection x

/-- `dim F`. -/
noncomputable def dim (F : Subspace d) : ℝ := finrank ℝ F

/-- `cost F = ∑ i, ‖Q_F a i‖^p`. -/
noncomputable def cost (p : ℝ) (a : Fin n → Vec d) (F : Subspace d) : ℝ :=
  ∑ i, ‖resid F (a i)‖ ^ p

/-- `OPT = min over dim F ≤ k of cost F`. -/
noncomputable def opt (p : ℝ) (a : Fin n → Vec d) (k : ℕ) : ℝ :=
  sInf {c | ∃ F : Subspace d, finrank ℝ F ≤ k ∧ c = cost p a F}

/-- `Φ x = ∑ i, |⟨a i, x⟩|^p`. -/
noncomputable def energy (p : ℝ) (a : Fin n → Vec d) (x : Vec d) : ℝ := ∑ i, |⟪a i, x⟫| ^ p

/-- The head `H`: the span of the eigenvectors of `G` with eigenvalue at least `ρ`. -/
noncomputable def head (G : Mat d) (ρ : ℝ) : Subspace d :=
  ⨆ (μ : ℝ) (_ : ρ ≤ μ), Module.End.eigenspace (Matrix.toEuclideanLin G) μ

/-- Semidefinite order `A ≼ B`. -/
def Loewner (A B : Mat d) : Prop := ∀ x, quad A x ≤ quad B x

/-! ### Online weights at a fixed scale -/

/-- `G_{<i} = ∑ j < i, w j ^ ϑ • a j a jᵀ`. -/
noncomputable def gramBefore (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) : Mat d :=
  gram (fun j => if j < i then w j ^ theta p else 0) a

/-- Definition 5.1: online ridge Lewis weights at scale `λ`. -/
structure IsOnline (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  fixed : ∀ i, w i =
    invQuad (shift (gramBefore p a w i + outer (w i ^ theta p) (a i)) (rho p lam)) (a i) ^ (p / 2)

/-! ### Adaptive online weights -/

/-- Effective dimension `tr(G (G + ρ I)⁻¹)`, and `rank G` at `ρ = 0`. -/
noncomputable def deff (G : Mat d) (ρ : ℝ) : ℝ :=
  if ρ = 0 then (G.rank : ℝ) else (G * (shift G ρ)⁻¹).trace

/-- The least `ρ ≥ 0` with `deff G ρ ≤ 3k`. -/
noncomputable def adaptiveRho (k : ℕ) (G : Mat d) : ℝ :=
  sInf {ρ | 0 ≤ ρ ∧ deff G ρ ≤ 3 * k}

/-- `aᵀ M⁺ a` for positive semidefinite `M` and `a` in the range of `M`, in variational form. -/
noncomputable def pinvQuad (M : Mat d) (a : Vec d) : ℝ :=
  sSup (Set.range fun x : Vec d => 2 * ⟪a, x⟫ - quad M x)

/-- Definition 5.7: adaptive online ridge Lewis weights. When `ρ i = 0` and `a i` is outside the
range of `G_{<i}`, the only positive solution is `w i = 1`, as in the paper. -/
structure IsAdaptive (p : ℝ) (k : ℕ) (a : Fin n → Vec d) (w : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  fixed : ∀ i, w i =
    pinvQuad (shift (gramBefore p a w i + outer (w i ^ theta p) (a i))
      (adaptiveRho k (gramBefore p a w i))) (a i) ^ (p / 2)

/-- `κ` bounds the online condition number: every prefix has all nonzero singular values in
`[σ, κ σ]`. -/
def OnlineCond (a : Fin n → Vec d) (κ : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ (∀ x, ∑ j, ⟪a j, x⟫ ^ 2 ≤ (κ * σ) ^ 2 * ‖x‖ ^ 2) ∧
    ∀ i : Fin n, ∀ x ∈ Submodule.span ℝ (a '' {j | j ≤ i}),
      σ ^ 2 * ‖x‖ ^ 2 ≤ ∑ j ∈ univ.filter (· ≤ i), ⟪a j, x⟫ ^ 2

/-! ### Sampling -/

/-- A strong `ε`-coreset for subspaces of dimension at most `k`. -/
def IsCoreset (p : ℝ) (a : Fin n → Vec d) (k : ℕ) (ε : ℝ) (γ : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ γ i) ∧ ∀ F : Subspace d, finrank ℝ F ≤ k →
    |(∑ i, γ i * ‖resid F (a i)‖ ^ p) - cost p a F| ≤ ε * cost p a F

/-- Probability of the outcome `s` when each row `i` is kept independently with probability `pr i`. -/
def bernProb (pr : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∏ i, if s i then pr i else 1 - pr i

/-- Inverse-probability weights. -/
noncomputable def bernWeight (pr : Fin n → ℝ) (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then (pr i)⁻¹ else 0

/-- Probability of an event under independent sampling. -/
noncomputable def prob (pr : Fin n → ℝ) (E : (Fin n → Bool) → Prop) : ℝ :=
  open Classical in ∑ s, if E s then bernProb pr s else 0

/-- Expected number of kept rows. -/
def expectedSize (pr : Fin n → ℝ) : ℝ :=
  ∑ s, bernProb pr s * ((univ.filter fun i => s i = true).card : ℝ)

end RidgeLewis
