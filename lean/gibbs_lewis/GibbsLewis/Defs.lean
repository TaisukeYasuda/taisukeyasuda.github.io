import Mathlib

/-!
# Definitions for "ℓp Gibbs scores are Lewis weights"

Everything a reader must inspect to trust the statements lives in this file.
-/

namespace GibbsLewis

open MeasureTheory Real Finset

/-- Vectors in `ℝ^d`, with Lebesgue measure `volume`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

variable {n d : ℕ}

/-- Euclidean inner product. -/
def dot (x y : Vec d) : ℝ := ∑ k, x k * y k

/-- `‖Ax‖_p^p = ∑ i, |⟨a i, x⟩|^p`. -/
noncomputable def energy (p : ℝ) (a : Fin n → Vec d) (x : Vec d) : ℝ :=
  ∑ i, |dot (a i) x| ^ p

/-- Expectation of `f` under the probability measure with density proportional to `exp (-F)`. -/
noncomputable def gibbsExp (F f : Vec d → ℝ) : ℝ :=
  (∫ x, f x * exp (-F x)) / ∫ x, exp (-F x)

/-- The Gibbs score `τ i = E |⟨a i, g⟩|^p`, where `g` has density proportional to
`exp (-‖Ax‖_p^p)`. -/
noncomputable def gibbsScore (p : ℝ) (a : Fin n → Vec d) (i : Fin n) : ℝ :=
  gibbsExp (energy p a) fun x => |dot (a i) x| ^ p

/-- The reweighted Gram matrix `H = ∑ j, w j ^ (1 - 2/p) • a j a jᵀ`. -/
noncomputable def lewisGram (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j, (w j ^ (1 - 2 / p)) • Matrix.vecMulVec (a j) (a j)

/-- `w` are the `ℓp` Lewis weights of the full-rank matrix with rows `a`:
`w i > 0`, `H` is invertible, and `w i = (a iᵀ H⁻¹ a i)^(p/2)`. -/
structure IsLewisWeights (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  det_ne_zero : (lewisGram p a w).det ≠ 0
  fixed : ∀ i, w i = (dot (a i) ((lewisGram p a w)⁻¹.mulVec (a i))) ^ (p / 2)

/-! ### Lewis coordinates (used internally) -/

/-- A weighted frame in Lewis position: unit vectors `u i`, weights `w i > 0`,
`∑ i, w i • u i u iᵀ = I`. -/
structure IsFrame (u : Fin n → Vec d) (w : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  unit : ∀ i, dot (u i) (u i) = 1
  iso : ∀ x y : Vec d, ∑ i, w i * dot (u i) x * dot (u i) y = dot x y

/-- `F x = ∑ i, w i * |⟨u i, x⟩|^p`. -/
noncomputable def frameEnergy (p : ℝ) (u : Fin n → Vec d) (w : Fin n → ℝ) (x : Vec d) : ℝ :=
  ∑ i, w i * |dot (u i) x| ^ p

end GibbsLewis
