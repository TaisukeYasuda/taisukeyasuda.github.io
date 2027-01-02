import RidgeLewis.CoreAuxBase

namespace RidgeLewis.CoreAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ}

/-- Standing data for the oversampling theorem. -/
structure Ctx (n d : ℕ) where
  lam : ℝ
  k : ℝ
  α : ℝ
  a : Fin n → Vec d
  w : Fin n → ℝ
  pr : Fin n → ℝ
  hs : Setting 1 lam a
  hw : IsRLW 1 lam a w
  hpr : IsProb pr
  hk : 1 ≤ k
  hα : 0 < α
  hrate : ∀ i, pr i < 1 → α * w i ≤ pr i
  hmass : mass w ≤ 2 * k
  hn : 0 < n
  hlog : log (2 * n) ≤ α

/-- `Φ x = ∑ i, |⟨a i, x⟩|`. -/
noncomputable def phi (a : Fin n → Vec d) (x : Vec d) : ℝ := ∑ i, |⟪a i, x⟫|

theorem phi_nonneg (a : Fin n → Vec d) (x : Vec d) : 0 ≤ phi a x :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Scalar core of the duality bound. -/
theorem sq_three_le {s1 s2 s3 m P Q R V R0 : ℝ} (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (hV : 0 ≤ V) (hR : 0 ≤ R) (hR0 : 0 ≤ R0)
    (h1 : s1 ^ 2 ≤ m * P ^ 2) (h2 : s2 ^ 2 ≤ Q * R) (h3 : s3 ^ 2 ≤ V * R0) :
    (s1 + s2 + s3) ^ 2 ≤ 3 * (m + Q + V) * (P ^ 2 + R + R0) := by
  have e1 : (s1 + s2 + s3) ^ 2 ≤ 3 * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) := by
    nlinarith [sq_nonneg (s1 - s2), sq_nonneg (s1 - s3), sq_nonneg (s2 - s3)]
  have hP := sq_nonneg P
  have e2 : m * P ^ 2 + Q * R + V * R0 ≤ (m + Q + V) * (P ^ 2 + R + R0) := by
    nlinarith [mul_nonneg hm hR, mul_nonneg hm hR0, mul_nonneg hQ hP, mul_nonneg hQ hR0,
      mul_nonneg hV hP, mul_nonneg hV hR]
  nlinarith

namespace Ctx

variable (C : Ctx n d)

theorem k_pos : 0 < C.k := lt_of_lt_of_le one_pos C.hk

theorem nonempty (C : Ctx n d) : Nonempty (Fin n) := ⟨⟨0, C.hn⟩⟩

theorem ridge : IsRidge (rho 1 C.lam) (M 1 C.lam C.a C.w) := 
  isRidge_gram (fun i => rpow_nonneg (C.hw.pos i).le _) C.a (rho_pos C.hs.lam_pos)

theorem q_eq (i : Fin n) : invQuad (M 1 C.lam C.a C.w) (C.a i) = C.w i ^ 2 :=
  q_one C.hs C.hw i

/-- `M⁻¹ v`. -/
noncomputable def sol (v : Vec d) : Vec d := app (M 1 C.lam C.a C.w)⁻¹ v

theorem inner_sol (v x : Vec d) :
    ⟪v, x⟫ = (∑ j, ⟪C.a j, C.sol v⟫ / C.w j * ⟪C.a j, x⟫) + C.lam ^ 2 * ⟪C.sol v, x⟫ := by
  have h : app (M 1 C.lam C.a C.w) (C.sol v) = v := C.ridge.app_inv v
  have h' : app (M 1 C.lam C.a C.w) (C.sol v) =
      (∑ i, (C.w i ^ theta 1 * ⟪C.a i, C.sol v⟫) • C.a i) + rho 1 C.lam • C.sol v := by
    rw [M, G, app_shift, app_gram]
  rw [h] at h'
  nth_rw 1 [h']
  rw [inner_add_left, sum_inner, real_inner_smul_left, rho_one]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, rpow_theta_one]
  ring

theorem quad_sol (v : Vec d) :
    quad (M 1 C.lam C.a C.w) (C.sol v) = invQuad (M 1 C.lam C.a C.w) v :=
  (C.ridge.invQuad_eq v).symm

theorem sol_symm (u v : Vec d) : ⟪u, C.sol v⟫ = ⟪v, C.sol u⟫ := by
  have hu : app (M 1 C.lam C.a C.w) (C.sol u) = u := C.ridge.app_inv u
  have hv : app (M 1 C.lam C.a C.w) (C.sol v) = v := C.ridge.app_inv v
  calc ⟪u, C.sol v⟫ = ⟪app (M 1 C.lam C.a C.w) (C.sol u), C.sol v⟫ := by rw [hu]
    _ = ⟪C.sol u, app (M 1 C.lam C.a C.w) (C.sol v)⟫ := (C.ridge.inner_symm _ _).symm
    _ = ⟪v, C.sol u⟫ := by rw [hv, real_inner_comm]

/-! ### Masked variances -/

theorem mask_le (i : Fin n) : C.α * (mask C.pr i * C.w i) ≤ C.pr i := by
  unfold mask
  split_ifs with h
  · rw [one_mul]; exact C.hrate i h
  · simpa using (C.hpr i).1.le

/-- `(mask i * t)² / pr i ≤ (1/α) t² / w i`. -/
theorem var_le (i : Fin n) (t : ℝ) :
    (mask C.pr i * t) ^ 2 / C.pr i ≤ C.α⁻¹ * (t ^ 2 / C.w i) := by
  have hp := (C.hpr i).1
  have hw := C.hw.pos i
  have hα := C.hα
  unfold mask
  split_ifs with h
  · have hr := C.hrate i h
    rw [one_mul, div_le_iff₀ hp]
    have : C.α⁻¹ * (t ^ 2 / C.w i) * C.pr i = t ^ 2 * (C.pr i / (C.α * C.w i)) := by
      field_simp
    rw [this]
    have h1 : 1 ≤ C.pr i / (C.α * C.w i) := (one_le_div (by positivity)).2 hr
    nlinarith [sq_nonneg t]
  · simp only [zero_mul]
    rw [zero_pow two_ne_zero, zero_div]
    positivity

theorem sum_var_le (t : Fin n → ℝ) :
    ∑ i, (mask C.pr i * t i) ^ 2 / C.pr i ≤ C.α⁻¹ * ∑ i, t i ^ 2 / C.w i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => C.var_le i (t i)

/-! ### The maximum term -/

/-- Coefficients of `⟨a j, M⁻¹ v⟩ / w j`. -/
noncomputable def coef (j i : Fin n) : ℝ := mask C.pr i * (⟪C.a i, C.sol (C.a j)⟫ / C.w j)

/-- `v = ∑ i, γ i • mask i • a i`. -/
noncomputable def vec (γ : Fin n → ℝ) : Vec d := ∑ i, γ i • (mask C.pr i • C.a i)

noncomputable def mx (γ : Fin n → ℝ) : ℝ :=
  have := C.nonempty
  supAbs fun j => ∑ i, γ i * C.coef j i

theorem mx_nonneg (γ : Fin n → ℝ) : 0 ≤ C.mx γ := by
  have := C.nonempty
  exact supAbs_nonneg _

theorem le_mx (γ : Fin n → ℝ) (j : Fin n) : |⟪C.a j, C.sol (C.vec γ)⟫ / C.w j| ≤ C.mx γ := by
  have := C.nonempty
  have : ⟪C.a j, C.sol (C.vec γ)⟫ / C.w j = ∑ i, γ i * C.coef j i := by
    rw [C.sol_symm, vec, sum_inner, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left, coef]
    ring
  rw [this]
  exact le_supAbs (fun j => ∑ i, γ i * C.coef j i) j

theorem coef_le (j i : Fin n) : |C.coef j i| ≤ C.α⁻¹ * C.pr i := by
  have hwi := C.hw.pos i
  have hwj := C.hw.pos j
  have hα := C.hα
  have h := C.ridge.sq_inner_le (C.a i) (C.sol (C.a j))
  rw [C.q_eq, C.quad_sol, C.q_eq] at h
  have h2 : |⟪C.a i, C.sol (C.a j)⟫| ≤ C.w i * C.w j :=
    abs_le_of_sq (by positivity) (by rw [mul_pow]; exact h)
  have h3 : |⟪C.a i, C.sol (C.a j)⟫ / C.w j| ≤ C.w i := by
    rw [abs_div, abs_of_pos hwj, div_le_iff₀ hwj]; exact h2
  rw [coef, abs_mul, abs_of_nonneg (mask_nonneg _ _)]
  calc mask C.pr i * |⟪C.a i, C.sol (C.a j)⟫ / C.w j|
      ≤ mask C.pr i * C.w i := mul_le_mul_of_nonneg_left h3 (mask_nonneg _ _)
    _ ≤ C.α⁻¹ * C.pr i := by
      rw [← div_eq_inv_mul, le_div_iff₀ hα, mul_comm]; exact C.mask_le i

theorem coef_var (j : Fin n) : ∑ i, C.coef j i ^ 2 / C.pr i ≤ C.α⁻¹ := by
  have hwj := C.hw.pos j
  refine (C.sum_var_le fun i => ⟪C.a i, C.sol (C.a j)⟫ / C.w j).trans ?_
  have h := quad_one C.lam C.a C.w (C.sol (C.a j))
  rw [C.quad_sol, C.q_eq] at h
  have e : ∑ i, (⟪C.a i, C.sol (C.a j)⟫ / C.w j) ^ 2 / C.w i =
      (∑ i, ⟪C.a i, C.sol (C.a j)⟫ ^ 2 / C.w i) / C.w j ^ 2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine mul_le_of_le_one_right (inv_nonneg.2 C.hα.le) ?_
  rw [div_le_one (by positivity)]
  have : 0 ≤ C.lam ^ 2 * ‖C.sol (C.a j)‖ ^ 2 := by positivity
  linarith

theorem mx_bound : sbexp C.pr (fun γ => C.mx γ ^ 2) ≤ 200 * (C.α⁻¹ * log (2 * n)) := by
  have := C.nonempty
  have hα := C.hα
  have h := sbexp_supAbs C.hpr C.coef (B := C.α⁻¹) (V := C.α⁻¹) (by positivity)
    (by positivity) C.coef_le C.coef_var
  rw [Fintype.card_fin] at h
  have hL : 0 ≤ log (2 * n) := le_trans (by norm_num) (half_le_log_n C.hn)
  have h0 : 0 ≤ C.α⁻¹ * log (2 * n) := by positivity
  have h1 : C.α⁻¹ * log (2 * n) ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hα]; exact C.hlog
  have h2 : C.α⁻¹ ^ 2 * log (2 * n) ^ 2 ≤ C.α⁻¹ * log (2 * n) := by
    rw [← mul_pow]; nlinarith
  change sbexp C.pr (fun γ => supAbs (fun j => ∑ i, γ i * C.coef j i) ^ 2) ≤ _
  linarith

/-! ### The ridge term -/

noncomputable def nq (γ : Fin n → ℝ) : ℝ := invQuad (M 1 C.lam C.a C.w) (C.vec γ)

theorem nq_nonneg (γ : Fin n → ℝ) : 0 ≤ C.nq γ := C.ridge.invQuad_nonneg _

theorem nq_bound : sbexp C.pr C.nq ≤ C.α⁻¹ * (2 * C.k) := by
  have h := sbexp_quad C.hpr (fun i => mask C.pr i • C.a i) (M 1 C.lam C.a C.w)⁻¹
  change sbexp C.pr (fun γ => quad (M 1 C.lam C.a C.w)⁻¹ (∑ i, γ i • (mask C.pr i • C.a i))) ≤ _
  rw [h]
  have e : ∀ i, quad (M 1 C.lam C.a C.w)⁻¹ (mask C.pr i • C.a i) / C.pr i =
      (mask C.pr i * C.w i) ^ 2 / C.pr i := by
    intro i
    have : quad (M 1 C.lam C.a C.w)⁻¹ (C.a i) = C.w i ^ 2 := C.q_eq i
    rw [mul_pow, ← this]
    unfold quad app
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [e]
  refine (C.sum_var_le C.w).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 C.hα.le))
  refine le_trans (le_of_eq ?_) C.hmass
  exact sum_congr rfl fun i _ => by rw [sq, mul_div_assoc, div_self (C.hw.pos i).ne', mul_one]

/-! ### The budget and the duality bound -/

/-- Squared budget in a fixed direction. -/
noncomputable def bud (R0 : ℝ) (x : Vec d) : ℝ :=
  phi C.a x ^ 2 + C.lam ^ 2 * C.k * ‖x‖ ^ 2 + R0

theorem le_bud (R0 : ℝ) (x : Vec d) : R0 ≤ C.bud R0 x := by
  have := C.k_pos
  have : 0 ≤ C.lam ^ 2 * C.k * ‖x‖ ^ 2 := by positivity
  unfold bud
  linarith [sq_nonneg (phi C.a x)]

theorem bud_pos {R0 : ℝ} (hR0 : 0 < R0) (x : Vec d) : 0 < C.bud R0 x :=
  lt_of_lt_of_le hR0 (C.le_bud R0 x)

/-- Tail sum. -/
noncomputable def tl (ξ γ : Fin n → ℝ) : ℝ := ∑ i, γ i * (mask C.pr i * ξ i)

noncomputable def tot (R0 : ℝ) (ξ γ : Fin n → ℝ) : ℝ :=
  C.mx γ ^ 2 + C.k⁻¹ * C.nq γ + R0⁻¹ * C.tl ξ γ ^ 2

theorem dual {R0 : ℝ} (hR0 : 0 < R0) (ξ γ : Fin n → ℝ) (x : Vec d) :
    (⟪C.vec γ, x⟫ + C.tl ξ γ) ^ 2 ≤ 3 * C.tot R0 ξ γ * C.bud R0 x := by
  have hk := C.k_pos
  have hlam := C.hs.lam_pos
  rw [C.inner_sol]
  refine sq_three_le (sq_nonneg _) (mul_nonneg (inv_nonneg.2 hk.le) (C.nq_nonneg γ))
    (by positivity) (by positivity) hR0.le ?_ ?_ ?_
  · rw [← mul_pow]
    have : |∑ j, ⟪C.a j, C.sol (C.vec γ)⟫ / C.w j * ⟪C.a j, x⟫| ≤ C.mx γ * phi C.a x := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [phi, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (C.le_mx γ j) (abs_nonneg _)
    have h := pow_le_pow_left₀ (abs_nonneg _) this 2
    rwa [sq_abs] at h
  · have h1 := C.ridge.norm_inv_le (C.vec γ)
    rw [rho_one] at h1
    change C.lam ^ 2 * ‖C.sol (C.vec γ)‖ ^ 2 ≤ C.nq γ at h1
    have h2 : ⟪C.sol (C.vec γ), x⟫ ^ 2 ≤ (‖C.sol (C.vec γ)‖ * ‖x‖) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (C.sol (C.vec γ)) x) 2
      rwa [sq_abs] at this
    have e : C.k⁻¹ * C.nq γ * (C.lam ^ 2 * C.k * ‖x‖ ^ 2) = C.nq γ * (C.lam ^ 2 * ‖x‖ ^ 2) := by
      field_simp
    rw [e]
    calc (C.lam ^ 2 * ⟪C.sol (C.vec γ), x⟫) ^ 2
        = C.lam ^ 2 * C.lam ^ 2 * ⟪C.sol (C.vec γ), x⟫ ^ 2 := by ring
      _ ≤ C.lam ^ 2 * C.lam ^ 2 * (‖C.sol (C.vec γ)‖ * ‖x‖) ^ 2 := by gcongr
      _ = (C.lam ^ 2 * ‖C.sol (C.vec γ)‖ ^ 2) * (C.lam ^ 2 * ‖x‖ ^ 2) := by ring
      _ ≤ C.nq γ * (C.lam ^ 2 * ‖x‖ ^ 2) := by gcongr
  · rw [mul_comm R0⁻¹, mul_assoc, inv_mul_cancel₀ hR0.ne', mul_one]

/-- Tail variance. -/
noncomputable def tv (ξ : Fin n → ℝ) : ℝ := ∑ i, ξ i ^ 2 / C.w i

theorem tot_bound {R0 : ℝ} (hR0 : 0 < R0) (ξ : Fin n → ℝ) :
    sbexp C.pr (C.tot R0 ξ) ≤
      204 * (C.α⁻¹ * log (2 * n)) + C.α⁻¹ * R0⁻¹ * C.tv ξ := by
  have hk := C.k_pos
  have hα := C.hα
  unfold tot
  rw [sbexp_add, sbexp_add, sbexp_mul, sbexp_mul]
  have h1 := C.mx_bound
  have h2 : C.k⁻¹ * sbexp C.pr C.nq ≤ 2 * C.α⁻¹ := by
    refine (mul_le_mul_of_nonneg_left C.nq_bound (inv_nonneg.2 hk.le)).trans (le_of_eq ?_)
    field_simp
  have h3 : sbexp C.pr (fun γ => C.tl ξ γ ^ 2) ≤ C.α⁻¹ * C.tv ξ := by
    unfold tl
    rw [sbexp_sq C.hpr]
    exact C.sum_var_le ξ
  have h4 : R0⁻¹ * sbexp C.pr (fun γ => C.tl ξ γ ^ 2) ≤ C.α⁻¹ * R0⁻¹ * C.tv ξ := by
    refine (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hR0.le)).trans (le_of_eq ?_)
    ring
  have h5 : C.α⁻¹ * (1 / 2) ≤ C.α⁻¹ * log (2 * n) :=
    mul_le_mul_of_nonneg_left (half_le_log_n C.hn) (inv_nonneg.2 hα.le)
  linarith

/-! ### The bound in a fixed direction -/

theorem dir_bound {R0 : ℝ} (hR0 : 0 < R0) (ξ : Fin n → ℝ) (x : (Fin n → Bool) → Vec d)
    (r : (Fin n → Bool) → Fin n → ℝ) (hr : ∀ t i, r t i = ⟪C.a i, x t⟫ + ξ i) :
    bexp C.pr (fun s => err C.pr s (r s) ^ 2 / C.bud R0 (x s)) ≤
      40000 * (C.α⁻¹ * log (2 * n)) + 200 * (C.α⁻¹ * R0⁻¹) * C.tv ξ := by
  let θ : (Fin n → Bool) → Fin n → ℝ := fun t i => r t i / sqrt (C.bud R0 (x t))
  have hsq : ∀ t, sqrt (C.bud R0 (x t)) ^ 2 = C.bud R0 (x t) :=
    fun t => sq_sqrt (C.bud_pos hR0 _).le
  have h := symm_contract C.hpr (mask C.pr) (mask_nonneg _) θ
  have hL : bexp C.pr (fun s => err C.pr s (r s) ^ 2 / C.bud R0 (x s)) ≤
      bexp C.pr (fun s => supAbs (fun t => ∑ i, (bernWeight C.pr s i - 1) *
        (mask C.pr i * |θ t i|)) ^ 2) := by
    refine bexp_mono C.hpr fun s => ?_
    have e : ∑ i, (bernWeight C.pr s i - 1) * (mask C.pr i * |θ s i|) =
        err C.pr s (r s) / sqrt (C.bud R0 (x s)) := by
      rw [err, sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [θ]
      rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
      ring
    have h1 : |err C.pr s (r s) / sqrt (C.bud R0 (x s))| ≤
        supAbs (fun t => ∑ i, (bernWeight C.pr s i - 1) * (mask C.pr i * |θ t i|)) := by
      rw [← e]
      exact le_supAbs (fun t => ∑ i, (bernWeight C.pr s i - 1) * (mask C.pr i * |θ t i|)) s
    have h' := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs, div_pow, hsq] at h'
  have hR : sbexp C.pr (fun γ => supAbs (fun t => ∑ i, γ i * (mask C.pr i * θ t i)) ^ 2) ≤
      sbexp C.pr (fun γ => 3 * C.tot R0 ξ γ) := by
    refine sbexp_mono C.hpr fun γ => supAbs_sq_le fun t => ?_
    have e : ∑ i, γ i * (mask C.pr i * θ t i) =
        (⟪C.vec γ, x t⟫ + C.tl ξ γ) / sqrt (C.bud R0 (x t)) := by
      rw [vec, tl, sum_inner, ← sum_add_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [θ]
      rw [real_inner_smul_left, real_inner_smul_left, hr]
      ring
    rw [e, div_pow, hsq, div_le_iff₀ (C.bud_pos hR0 _)]
    exact C.dual hR0 ξ γ (x t)
  rw [sbexp_mul] at hR
  have hT := C.tot_bound hR0 ξ
  have hα := C.hα
  have hL0 : 0 ≤ C.α⁻¹ * log (2 * n) :=
    mul_nonneg (inv_nonneg.2 hα.le) (le_trans (by norm_num) (half_le_log_n C.hn))
  have htv : 0 ≤ C.tv ξ := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (C.hw.pos i).le
  have h0 : 0 ≤ C.α⁻¹ * R0⁻¹ * C.tv ξ := by positivity
  have hfin := hL.trans (h.trans (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 64)))
  linarith

end Ctx

end RidgeLewis.CoreAux
