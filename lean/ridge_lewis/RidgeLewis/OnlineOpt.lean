import RidgeLewis.OnlineCore

/-! # Helpers for `Online.lean`: the mass bounds and the two-row example -/

namespace RidgeLewis.OnlineAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

theorem mass_aux (hs : Setting p lam a) (h : IsOnline p lam a w) (F : Subspace d)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, quad (G p a w) x ≤ B * ‖x‖ ^ 2) :
    mass w ≤ bp p * dim F * log (1 + B / rho p lam) + cost p a F / lam := by
  have hp := p_pos hs
  have hρ : 0 < rho p lam := rho_pos hs.lam_pos
  obtain ⟨l, hl, hW⟩ := exists_flag F
  have hR := ridge_pre hs h.pos
  let c : Fin n → ℝ := fun i => w i ^ theta p
  let o : Fin n → ℝ := fun i => c i * rq (pre p lam a w (i + 1)) (cutAll l ⊤) (a i)
  let t : Fin n → ℝ := fun i => ‖resid F (a i)‖ ^ p / lam
  have hc : ∀ i, 0 ≤ c i := fun i => (rpow_pos_of_pos (h.pos i) _).le
  have hwi : ∀ i : Fin n, c i * invQuad (pre p lam a w (i + 1)) (a i) = w i := by
    intro i
    rw [← aft_eq_pre, inv_aft hs h i]
    exact theta_mul (h.pos i) p
  have hγ : 1 ≤ 1 + B / rho p lam := by
    have := div_nonneg hB0 hρ.le; linarith
  have hsum : ∑ i, (w i - o i) ≤ dim F * log (1 + B / rho p lam) := by
    let f : ℕ → ℝ := fun m => log (pot l ⊤ (pre p lam a w m))
    have h1 : ∑ i, (w i - o i) ≤ ∑ i : Fin n, (f i - f (i + 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hwi i]
      exact step_le (hR i) (hR (i + 1)) (hc i) (upd_pre p lam a w i) l
    rw [telescope] at h1
    refine h1.trans ?_
    have h2 := pot_le_mul (hR 0) (hR n) hγ (fun x => ?_) l ⊤
    · rw [hl] at h2
      have hP0 := pot_pos (hR 0) l ⊤
      have hPn := pot_pos (hR n) l ⊤
      have hγ0 : 0 < 1 + B / rho p lam := by linarith
      have h3 := log_le_log hP0 h2
      rw [log_mul (by positivity) hPn.ne', log_pow] at h3
      change log _ - log _ ≤ _
      unfold dim
      linarith
    · rw [pre_n, quad_pre_zero, M, quad_shift]
      have : (1 + B / rho p lam) * (rho p lam * ‖x‖ ^ 2) =
          B * ‖x‖ ^ 2 + rho p lam * ‖x‖ ^ 2 := by field_simp; ring
      rw [this]
      linarith [hB x]
  have hD : 0 ≤ dim F * log (1 + B / rho p lam) :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg hγ)
  have key := mass_of_split (w := w) (o := o) (t := t) hp hD h.pos
    (fun i => div_nonneg (rpow_nonneg (norm_nonneg _) _) hs.lam_pos.le)
    (fun i => by
      rw [← hwi i]
      refine mul_le_mul_of_nonneg_left ?_ (hc i)
      rw [← rq_top (hR (i + 1))]
      exact rq_cutAll_le (hR _) l ⊤ _)
    (fun i => by
      refine mul_le_mul_of_nonneg_left ?_ (hc i)
      have e : t i ^ (2 / p) = ‖resid F (a i)‖ ^ 2 / rho p lam := by
        simp only [t]
        rw [← sq_div_rho_rpow hp hs.lam_pos (norm_nonneg _), back hp (by positivity)]
      rw [e, le_div_iff₀ hρ, mul_comm]
      exact rq_le_resid (hR _) hW _)
    hsum
  rw [mul_assoc, cost, Finset.sum_div]
  exact key

/-! ### Choice of `B` -/

theorem resid_bot (x : Vec d) : resid ⊥ x = x := by
  simp [resid]

theorem energy_le (hs : Setting p lam a) (x : Vec d) :
    energy p a x ≤ cost p a ⊥ * ‖x‖ ^ p := by
  rw [energy, cost, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [resid_bot, ← mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) (p_pos hs).le

theorem energy_nonneg (p : ℝ) (a : Fin n → Vec d) (x : Vec d) : 0 ≤ energy p a x :=
  Finset.sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _

theorem mass_nonneg (h : IsOnline p lam a w) : 0 ≤ mass w :=
  Finset.sum_nonneg fun i _ => (h.pos i).le

/-- From `X^(p/2) ≤ Y * lam * ‖x‖^p` get `X ≤ Y^(2/p) ρ ‖x‖²`. -/
theorem unpow {X Y s : ℝ} (hp : 0 < p) (hlam : 0 < lam) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hs : 0 ≤ s) (h : X ^ (p / 2) ≤ Y * lam * s ^ p) :
    X ≤ Y ^ (2 / p) * rho p lam * s ^ 2 := by
  have hρ : 0 < rho p lam := rho_pos hlam
  have h2 : Y * lam * s ^ p = (Y ^ (2 / p) * rho p lam * s ^ 2) ^ (p / 2) := by
    have e := sq_div_rho_rpow (t := s) hp hlam hs
    rw [div_rpow (by positivity) hρ.le, rho_rpow hp hlam, div_eq_div_iff hlam.ne' hlam.ne'] at e
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) hρ.le,
      fwd hp hY, rho_rpow hp hlam]
    linear_combination -Y * e
  rw [h2] at h
  exact (rpow_le_rpow_iff hX (by positivity) (by positivity)).mp h

theorem oneSided_aux (hs : Setting p lam a) (h : IsOnline p lam a w) :
    IsOneSided p lam 1 a w := by
  refine ⟨h.pos, fun i => ?_⟩
  have hA : IsRidge (rho p lam) (aft p lam a w i) := by
    rw [aft_eq_pre]; exact ridge_pre hs h.pos _
  have h1 := invQuad_le_mul hA (ridge_M hs h.pos) one_pos (aft_le_M h.pos i) (a i)
  rw [one_mul, inv_aft hs h i] at h1
  rw [one_mul, ← theta_mul (h.pos i) p]
  exact mul_le_mul_of_nonneg_left h1 (rpow_pos_of_pos (h.pos i) _).le

theorem log_bound_le_two (hs : Setting p lam a) (h : IsOnline p lam a w) (hp2 : p ≤ 2) :
    ∃ B, 0 ≤ B ∧ (∀ x, quad (G p a w) x ≤ B * ‖x‖ ^ 2) ∧
      bp p * log (1 + B / rho p lam) = 2 / p * log (2 + 2 * (cost p a ⊥ / lam)) := by
  have hp := p_pos hs
  have hlam := hs.lam_pos
  have hρ : 0 < rho p lam := rho_pos hlam
  set Φ := cost p a ⊥ / lam with hΦ
  have hΦ0 : 0 ≤ Φ := div_nonneg (cost_nonneg _ _ _) hlam.le
  set Y := 2 + 2 * Φ with hY
  have hY1 : 1 ≤ Y := by linarith
  have hZ : 1 ≤ Y ^ (2 / p) := one_le_rpow hY1 (by positivity)
  refine ⟨(Y ^ (2 / p) - 1) * rho p lam, mul_nonneg (by linarith) hρ.le, fun x => ?_, ?_⟩
  · have g := geom_le_two hs hp2 le_rfl (oneSided_aux hs h) x
    rw [one_rpow, mul_one] at g
    have e := energy_le hs x
    have hX := quad_nonneg' (ridge_M hs h.pos) x
    have hcost : cost p a ⊥ = Φ * lam := by rw [hΦ]; field_simp
    rw [hcost] at e
    have := unpow hp hlam hX (by linarith : 0 ≤ Y) (norm_nonneg x) (by rw [hY]; nlinarith)
    rw [M, quad_shift] at this
    linarith
  · rw [mul_div_cancel_right₀ _ hρ.ne', add_sub_cancel, log_rpow (by linarith), bp,
      max_eq_left (by linarith), one_mul]

theorem log_bound_ge_two (hs : Setting p lam a) (h : IsOnline p lam a w) (hp2 : 2 ≤ p) :
    ∃ B, 0 ≤ B ∧ (∀ x, quad (G p a w) x ≤ B * ‖x‖ ^ 2) ∧
      bp p * log (1 + B / rho p lam) ≤
        p / 2 * log (1 + mass w) + p / 2 * log (1 + cost p a ⊥ / lam) := by
  have hp := p_pos hs
  have hlam := hs.lam_pos
  have hρ : 0 < rho p lam := rho_pos hlam
  set Φ := cost p a ⊥ / lam with hΦ
  have hΦ0 : 0 ≤ Φ := div_nonneg (cost_nonneg _ _ _) hlam.le
  have hW0 := mass_nonneg h
  set Z := mass w ^ theta p * Φ ^ (2 / p) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hz1 : 2 / p ≤ 1 := by rw [div_le_one hp]; exact hp2
  refine ⟨Z * rho p lam, by positivity, fun x => ?_, ?_⟩
  · refine (geom_gram hs hp2 h.pos x).trans ?_
    rw [hZ, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hW0 _)
    have e := energy_le hs x
    have hcost : cost p a ⊥ = Φ * lam := by rw [hΦ]; field_simp
    rw [hcost] at e
    have := unpow (X := energy p a x ^ (2 / p)) hp hlam (rpow_nonneg (energy_nonneg p a x) _)
      hΦ0 (norm_nonneg x) (by rw [fwd hp (energy_nonneg p a x)]; exact e)
    linarith
  · rw [mul_div_cancel_right₀ _ hρ.ne', bp, max_eq_right (by linarith), ← mul_add,
      ← log_mul (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by positivity)
    have h1 : Z ≤ theta p * mass w + 2 / p * Φ := young_mass hp2 hW0 hΦ0
    have hz : 0 < 2 / p := by positivity
    have h2 : theta p * mass w ≤ mass w := by
      unfold theta; nlinarith
    have h3 : 2 / p * Φ ≤ Φ := by nlinarith
    nlinarith [mul_nonneg hW0 hΦ0]

theorem via_opt (hs : Setting p lam a) (h : IsOnline p lam a w) (k : ℕ) {B A : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, quad (G p a w) x ≤ B * ‖x‖ ^ 2)
    (hA0 : 0 ≤ A) (hA : bp p * log (1 + B / rho p lam) ≤ A) :
    mass w ≤ A * k + opt p a k / lam := by
  have hlam := hs.lam_pos
  have := le_opt (p := p) (a := a) (k := k) (W := mass w) hA0 (one_div_nonneg.mpr hlam.le)
    (fun F _ => by
      have h1 := mass_aux hs h F hB0 hB
      have h2 : bp p * log (1 + B / rho p lam) * dim F ≤ A * dim F :=
        mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
      rw [one_div_mul_eq_div]
      linarith)
  rwa [one_div_mul_eq_div] at this

/-- Scalar self-bounding. -/
theorem self_bound {W T K L : ℝ} (hp2 : 2 ≤ p) (hK : 1 ≤ K) (hW : 0 ≤ W)
    (hL : 1 / 2 ≤ L) (hLK : log K ≤ L)
    (h : W ≤ (p / 2 * log (1 + W) + p / 2 * L) * K + T) :
    W ≤ (2 * p ^ 2 + 2 * p) * K * L + 2 * T := by
  have hp : 0 < p := by linarith
  have hK0 : 0 < K := by linarith
  have hs : 1 ≤ p * K := by nlinarith
  have hs0 : 0 < p * K := by linarith
  have h1 : log (1 + W) ≤ log (p * K) + W / (p * K) := by
    have e : log (1 + W) = log (p * K) + log ((1 + W) / (p * K)) := by
      rw [log_div (by positivity) hs0.ne']; ring
    have := log_le_sub_one_of_pos (show 0 < (1 + W) / (p * K) by positivity)
    have e2 : (1 + W) / (p * K) - 1 ≤ W / (p * K) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hs0, add_mul, div_mul_cancel₀ _ hs0.ne']
      linarith
    linarith
  have h2 : log (p * K) ≤ (2 * p + 1) * L := by
    rw [log_mul hp.ne' hK0.ne']
    have := log_le_sub_one_of_pos hp
    nlinarith
  have h3 : p / 2 * log (1 + W) * K ≤ p / 2 * ((2 * p + 1) * L) * K + W / 2 := by
    have h4 : log (1 + W) ≤ (2 * p + 1) * L + W / (p * K) := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ p / 2 * K by positivity)
    have e : p / 2 * K * ((2 * p + 1) * L + W / (p * K)) =
        p / 2 * ((2 * p + 1) * L) * K + W / 2 := by field_simp
    linarith
  linarith

theorem opt_aux (hp1 : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      Setting p lam a → IsOnline p lam a w → 1 ≤ k →
      mass w ≤ C * k * log (2 * k + cost p a ⊥ / lam) + 2 * opt p a k / lam := by
  have hp : 0 < p := by linarith
  refine ⟨2 * p ^ 2 + 2 * p + 4 / p, by positivity, ?_⟩
  intro n d k lam a w hs h hk
  have hlam := hs.lam_pos
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Φ := cost p a ⊥ / lam with hΦ
  have hΦ0 : 0 ≤ Φ := div_nonneg (cost_nonneg _ _ _) hlam.le
  set L := log (2 * k + Φ) with hL
  have hL2 : log 2 ≤ L := log_le_log two_pos (by linarith)
  have hL0 : 1 / 2 ≤ L := by linarith [log_two_gt_d9]
  have hT : 0 ≤ opt p a k / lam := div_nonneg (opt_nonneg _ _ _) hlam.le
  rw [mul_div_assoc]
  have hKL : 0 ≤ (k : ℝ) * L := mul_nonneg (by linarith) (by linarith)
  rcases le_or_gt p 2 with hp2 | hp2
  · obtain ⟨B, hB0, hB, hlog⟩ := log_bound_le_two hs h hp2
    rw [← hΦ] at hlog
    have hY : log (2 + 2 * Φ) ≤ 2 * L := by
      have : 2 * L = log ((2 * k + Φ) ^ 2) := by rw [log_pow]; push_cast; rfl
      rw [this]
      exact log_le_log (by positivity) (by nlinarith)
    have hA0 : 0 ≤ 2 / p * log (2 + 2 * Φ) :=
      mul_nonneg (by positivity) (log_nonneg (by linarith))
    have h1 := via_opt hs h k hB0 hB hA0 hlog.le
    have h2 : 2 / p * log (2 + 2 * Φ) * k ≤ (2 * p ^ 2 + 2 * p + 4 / p) * k * L := by
      have h3 : 2 / p * log (2 + 2 * Φ) ≤ 4 / p * L := by
        have := mul_le_mul_of_nonneg_left hY (show 0 ≤ 2 / p by positivity)
        calc _ ≤ _ := this
          _ = _ := by ring
      have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ k by linarith)
      have h5 : 0 ≤ (2 * p ^ 2 + 2 * p) * (k * L) := by positivity
      linarith
    linarith
  · obtain ⟨B, hB0, hB, hlog⟩ := log_bound_ge_two hs h hp2.le
    rw [← hΦ] at hlog
    have hW := mass_nonneg h
    have hA0 : 0 ≤ p / 2 * log (1 + mass w) + p / 2 * L := by
      have := log_nonneg (show 1 ≤ 1 + mass w by linarith)
      have : 0 ≤ L := by linarith
      positivity
    have hA : p / 2 * log (1 + Φ) ≤ p / 2 * L :=
      mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity)
    have h1 := via_opt hs h k hB0 hB hA0 (by linarith)
    have h2 := self_bound hp2.le hK hW hL0 (log_le_log (by linarith) (by linarith)) h1
    have h5 : 0 ≤ 4 / p * (k * L) := by positivity
    linarith

/-! ### The two-row example -/

theorem invQuad_scalar {ρ m : ℝ} {A : Mat d} (hA : IsRidge ρ A) (hm : 0 < m)
    (h : ∀ x, quad A x = m * ‖x‖ ^ 2) (b : Vec d) : invQuad A b = ‖b‖ ^ 2 / m := by
  apply le_antisymm
  · rw [le_div_iff₀ hm, mul_comm]
    have h1 := hA.invQuad_eq b
    rw [h] at h1
    have h2 : invQuad A b ≤ ‖b‖ * ‖app A⁻¹ b‖ := real_inner_le_norm _ _
    have h0 := hA.invQuad_nonneg b
    have h3 : invQuad A b ^ 2 ≤ (‖b‖ * ‖app A⁻¹ b‖) ^ 2 := pow_le_pow_left₀ h0 h2 2
    rcases h0.eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]; positivity
    · refine le_of_mul_le_mul_left ?_ h4
      have h5 := mul_le_mul_of_nonneg_left h3 hm.le
      have h6 : ‖b‖ ^ 2 * invQuad A b = ‖b‖ ^ 2 * (m * ‖app A⁻¹ b‖ ^ 2) := by rw [← h1]
      nlinarith
  · have h1 := hA.le_invQuad b (m⁻¹ • b)
    rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_inv,
      Real.norm_of_nonneg hm.le] at h1
    have : 2 * (m⁻¹ * ‖b‖ ^ 2) - m * (m⁻¹ * ‖b‖) ^ 2 = ‖b‖ ^ 2 / m := by field_simp; ring
    linarith

noncomputable def ex : Fin 2 → Vec 1 := ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 2]

theorem nsq1 (x : Vec 1) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem ex_inner0 (x : Vec 1) : ⟪ex 0, x⟫ = x 0 := by
  simp [ex, EuclideanSpace.inner_single_left]

theorem ex_inner1 (x : Vec 1) : ⟪ex 1, x⟫ = 2 * x 0 := by
  simp [ex, EuclideanSpace.inner_single_left]

theorem ex_n0 : ‖ex 0‖ ^ 2 = 1 := by rw [nsq1]; simp [ex]
theorem ex_n1 : ‖ex 1‖ ^ 2 = 4 := by rw [nsq1]; norm_num [ex]

theorem rho4 : rho 4 1 = 1 := by simp [rho]

theorem ex_setting : Setting 4 1 ex := by
  refine ⟨by norm_num, one_pos, fun i => ?_⟩
  intro h0
  fin_cases i
  · have := ex_n0; simp at h0; rw [h0] at this; simp at this
  · have := ex_n1; simp at h0; rw [h0] at this; simp at this

theorem ex_gram (c : Fin 2 → ℝ) (x : Vec 1) :
    quad (gram c ex) x = (c 0 + 4 * c 1) * ‖x‖ ^ 2 := by
  rw [quad_gram, Fin.sum_univ_two, ex_inner0, ex_inner1, nsq1]; ring

theorem sq_half {t : ℝ} (ht : 0 ≤ t) : (t ^ 2) ^ theta 4 = t := by
  rw [← rpow_natCast, ← rpow_mul ht]; norm_num [theta]

theorem half_sq {t : ℝ} (ht : 0 ≤ t) : (t ^ (2 / (4 : ℝ))) ^ 2 = t := by
  rw [← rpow_natCast, ← rpow_mul ht]; norm_num

theorem pow4 (t : ℝ) : t ^ ((4 : ℝ) / 2) = t ^ 2 := by
  rw [show (4 : ℝ) / 2 = 2 by norm_num, rpow_two]

theorem ex_online {w : Fin 2 → ℝ} (h : IsOnline 4 1 ex w) : w 1 < 0.84 ^ 2 := by
  have hs := ex_setting
  have hp : (0 : ℝ) < 4 := by norm_num
  have hb0 : invQuad (bef 4 1 ex w 0) (ex 0) = 1 := by
    rw [invQuad_scalar (ridge_bef hs h.pos 0) one_pos (fun x => ?_), ex_n0, div_one]
    rw [bef, quad_shift, gramBefore, ex_gram, rho4]; simp
  have s0 := step_of h hs 0
  rw [hb0] at s0
  have e0 := s0.eq hp one_pos
  set x := w 0 ^ (2 / (4 : ℝ)) with hx
  have hx0 : 0 < x := rpow_pos_of_pos (h.pos 0) _
  have hx2 : x ^ 2 = w 0 := half_sq (h.pos 0).le
  rw [← hx2] at e0
  have hx6 : 0.6 ≤ x := by nlinarith
  have hc0 : w 0 ^ theta 4 = x := by rw [← hx2, sq_half hx0.le]
  have hm : 0 < x + 1 := by linarith
  have hb1 : invQuad (bef 4 1 ex w 1) (ex 1) = 4 / (x + 1) := by
    rw [invQuad_scalar (ridge_bef hs h.pos 1) hm (fun z => ?_), ex_n1]
    rw [bef, quad_shift, gramBefore, ex_gram, rho4]; simp [hc0]; ring
  have s1 := step_of h hs 1
  rw [hb1] at s1
  have e1 := s1.eq hp (by positivity)
  set y := w 1 ^ (2 / (4 : ℝ)) with hy
  have hy2 : y ^ 2 = w 1 := half_sq (h.pos 1).le
  rw [← hy2] at e1 ⊢
  have e2 : y * (x + 1) + y ^ 2 * 4 = 4 := by
    field_simp at e1; linarith
  have : y < 0.84 := by
    by_contra hc
    have hc' : 0.84 ≤ y := not_lt.mp hc
    nlinarith
  exact pow_lt_pow_left₀ this (rpow_nonneg (h.pos 1).le _) two_ne_zero

theorem ex_offline : ∃ ws, IsRLW 4 1 ex ws ∧ (0.84 : ℝ) ^ 2 < ws 1 := by
  let f : ℝ → ℝ := fun m => m * (m - 1)
  have hf : Continuous f := by fun_prop
  obtain ⟨m, ⟨hm1, hm2⟩, hfm⟩ := intermediate_value_Icc (show (4.6 : ℝ) ≤ 4.7 by norm_num)
    hf.continuousOn (show (17 : ℝ) ∈ Set.Icc (f 4.6) (f 4.7) by norm_num [f])
  simp only [f] at hfm
  have hm : 0 < m := by linarith
  let ws : Fin 2 → ℝ := ![(1 / m) ^ 2, (4 / m) ^ 2]
  have hw0 : ws 0 = (1 / m) ^ 2 := rfl
  have hw1 : ws 1 = (4 / m) ^ 2 := rfl
  have hpos : ∀ i, 0 < ws i := by
    rw [Fin.forall_fin_two, hw0, hw1]; constructor <;> positivity
  have hq : ∀ z, quad (M 4 1 ex ws) z = m * ‖z‖ ^ 2 := by
    intro z
    rw [M, G, quad_shift, ex_gram, rho4, hw0, hw1, sq_half (by positivity),
      sq_half (by positivity)]
    have : 1 / m + 4 * (4 / m) + 1 = m := by field_simp; linarith
    rw [← add_mul, this]
  have hR := ridge_M ex_setting hpos
  refine ⟨ws, ⟨hpos, ?_⟩, ?_⟩
  · rw [Fin.forall_fin_two, q, q, invQuad_scalar hR hm hq, invQuad_scalar hR hm hq, ex_n0,
      ex_n1, pow4, pow4]
    exact ⟨rfl, rfl⟩
  · rw [hw1]
    refine pow_lt_pow_left₀ ?_ (by norm_num) two_ne_zero
    rw [lt_div_iff₀ hm]; linarith

end RidgeLewis.OnlineAux
