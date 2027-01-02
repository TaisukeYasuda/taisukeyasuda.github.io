import RidgeLewis.Mass
import RidgeLewis.Geom
import RidgeLewis.Exist
import RidgeLewis.AdaptMass

set_option linter.unusedVariables false

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

/-- Lemma 5.8 in general form: weights whose scores sum to `3k` certify the scale. -/
theorem cert_le_two (hs : Setting p lam a) (hp : p ≤ 2) (h : IsOneSided p lam 1 a w) {k : ℕ}
    (hS : 3 * (k : ℝ) ≤ S p lam a w) : lam * k ≤ opt p a k := AdaptAux.cert_le_two' hs hp h hS

theorem cert_gt_two (hs : Setting p lam a) (hp : 2 < p) (hw : ∀ i, 0 < w i) {k : ℕ}
    (hS : 3 * (k : ℝ) ≤ S p lam a w) :
    lam * (2 * (k : ℝ)) ^ (p / 2) ≤ mass w ^ (p / 2 - 1) * opt p a k :=
  AdaptAux.cert_gt_two' hs hp hw hS

/-- Definition 5.7 is well defined. -/
theorem exists_adaptive (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0) :
    ∃! w, IsAdaptive p k a w := AdaptAux.exists_adaptive' hp ha

/-- The adaptive weights are one-sided at every scale at least the final one. -/
theorem adaptive_oneSided (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (hlam : 0 < lam) (hl : adaptiveRho k (G p a w) ≤ rho p lam) :
    IsOneSided p lam 1 a w := AdaptAux.oneSided' hp hk ha h hlam hl

/-- Lemma 5.8. -/
theorem adaptive_cert (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (hρ : 0 < adaptiveRho k (G p a w)) :
    let lam := adaptiveRho k (G p a w) ^ (p / 2)
    (p ≤ 2 → lam * k ≤ opt p a k) ∧
    (2 < p → lam * (2 * (k : ℝ)) ^ (p / 2) ≤ mass w ^ (p / 2 - 1) * opt p a k) :=
  AdaptAux.cert' hp hk ha h hρ

/-- First claim of Lemma 5.9. `i₀` is the first row with positive ridge. -/
theorem adaptive_later (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (i₀ : Fin n)
    (h₀ : 0 < adaptiveRho k (gramBefore p a w i₀))
    (hfirst : ∀ j < i₀, adaptiveRho k (gramBefore p a w j) = 0) :
    let r := adaptiveRho k (gramBefore p a w i₀)
    let R := adaptiveRho k (G p a w)
    ∑ i ∈ univ.filter (i₀ ≤ ·), w i ≤
      log (shift (R⁻¹ • G p a w) 1).det + (3 * k + 1) * log (R / r) :=
  AdaptAux.later'' hp hk ha h i₀ h₀

/-- Proposition 5.10. -/
theorem adaptive_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {p κ : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      1 ≤ p → 1 ≤ k → 1 ≤ n → (∀ i, a i ≠ 0) → IsAdaptive p k a w → 1 ≤ κ → OnlineCond a κ →
      mass w ≤ C * k * log (2 * n * κ) := AdaptAux.mass'

end RidgeLewis
