import RidgeLewis.Geom
import RidgeLewis.OnlineOpt

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

/-- Definition 5.1 is well defined. -/
theorem exists_online (hs : Setting p lam a) : ∃! w, IsOnline p lam a w := by
  obtain ⟨w, hw, hst⟩ := OnlineAux.exists_prefix hs n
  have h : IsOnline p lam a w := ⟨hw, fun i => OnlineAux.of_step hs hw i (hst i i.2)⟩
  exact ⟨w, h, fun w' h' => OnlineAux.online_unique hs h' h⟩

/-- (12). -/
theorem online_scalar (hs : Setting p lam a) (h : IsOnline p lam a w) (i : Fin n) :
    w i < 1 ∧ w i ^ (2 / p) / (1 - w i) =
      invQuad (shift (gramBefore p a w i) (rho p lam)) (a i) := by
  have s := OnlineAux.step_of h hs i
  have hQ := (OnlineAux.ridge_bef hs h.pos i).invQuad_pos (hs.ne_zero i)
  have h1 := s.lt_one (OnlineAux.p_pos hs) hQ
  have h2 := s.eq (OnlineAux.p_pos hs) hQ
  refine ⟨h1, ?_⟩
  rw [div_eq_iff (sub_pos.mpr h1).ne']
  unfold OnlineAux.bef at h2
  linear_combination h2

/-- Theorem 5.2(b). -/
theorem online_oneSided (hs : Setting p lam a) (h : IsOnline p lam a w) :
    IsOneSided p lam 1 a w :=
  OnlineAux.oneSided_aux hs h

/-- Lemma 5.4, with `B` any upper bound on `‖G‖₂`. -/
theorem online_mass (hs : Setting p lam a) (h : IsOnline p lam a w) (F : Subspace d)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, quad (G p a w) x ≤ B * ‖x‖ ^ 2) :
    mass w ≤ bp p * dim F * log (1 + B / rho p lam) + cost p a F / lam :=
  OnlineAux.mass_aux hs h F hB0 hB

/-- Theorem 5.2(a). -/
theorem online_mass_opt (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      Setting p lam a → IsOnline p lam a w → 1 ≤ k →
      mass w ≤ C * k * log (2 * k + cost p a ⊥ / lam) + 2 * opt p a k / lam :=
  OnlineAux.opt_aux hp

/-- Theorem 5.2(c), upper bounds. -/
theorem online_dom (hs : Setting p lam a) (h : IsOnline p lam a w) {ws : Fin n → ℝ}
    (hws : IsRLW p lam a ws) :
    (p ≤ 2 → (∀ i, ws i ≤ w i) ∧ Loewner (G p a w) (G p a ws)) ∧
    (2 < p → ∀ i, ws i ≤ 2 ^ (p / 2 - 1) * max (mass w) 1 ^ (p / 2 - 1) * w i) := by
  have h1 := online_oneSided hs h
  refine ⟨fun hp => ⟨fun i => ?_, dom_gram hs hp h1 hws⟩, fun hp i => ?_⟩
  · simpa using dom_le_two hs hp le_rfl h1 le_rfl hws i
  · simpa using dom_gt_two hs hp le_rfl h1 hws i

/-- The two-row example: exact domination fails for `p = 4`. -/
theorem online_dom_fails :
    let a : Fin 2 → Vec 1 := ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 2]
    ∃ w ws, IsOnline 4 1 a w ∧ IsRLW 4 1 a ws ∧ w 1 < ws 1 := by
  obtain ⟨w, hw, -⟩ := exists_online OnlineAux.ex_setting
  obtain ⟨ws, hws, hlt⟩ := OnlineAux.ex_offline
  exact ⟨w, ws, hw, hws, (OnlineAux.ex_online hw).trans hlt⟩

end RidgeLewis
