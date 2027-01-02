import RidgeLewis.AdaptLater

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RidgeLewis.AdaptAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ}

/-! ### Scalar bounds -/

theorem q_le_one {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) (ht1 : t ≤ 1) : t ^ (2 / p) ≤ 1 :=
  rpow_le_one ht.le ht1 (by positivity)

theorem coef_le_inv {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ theta p ≤ t⁻¹ := by
  have h1 : (t ^ (2 : ℝ)) ≤ t ^ (2 / p) :=
    rpow_le_rpow_of_exponent_ge ht ht1 (by rw [div_le_iff₀ (by linarith)]; linarith)
  rw [rpow_two] at h1
  rw [coef_eq ht, div_le_iff₀ (rpow_pos_of_pos ht _), inv_mul_eq_div, le_div_iff₀ ht]
  nlinarith

theorem term_le {p t v N T s : ℝ} (hp : 1 ≤ p) (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 < s)
    (hv : 0 ≤ v) (hN : 0 ≤ N) (hvN : v ≤ t ^ (2 / p) * N) (hvT : v ≤ T) :
    t ^ theta p * v ≤ N / s + s * T := by
  have hT : 0 ≤ T := hv.trans hvT
  have hc : 0 < t ^ theta p := rpow_pos_of_pos ht _
  have h1 : 0 ≤ N / s := by positivity
  have h2 : 0 ≤ s * T := by positivity
  rcases le_or_gt t (1 / s) with h | h
  · have : t ^ theta p * v ≤ t * N := by
      calc t ^ theta p * v ≤ t ^ theta p * (t ^ (2 / p) * N) :=
            mul_le_mul_of_nonneg_left hvN hc.le
        _ = t * N := by rw [← mul_assoc, coef_mul ht]
    have : t * N ≤ N / s := by
      rw [show N / s = 1 / s * N by ring]
      exact mul_le_mul_of_nonneg_right h hN
    linarith
  · have : t ^ theta p ≤ s := by
      refine (coef_le_inv hp ht ht1).trans ?_
      rw [div_lt_iff₀ hs] at h
      rw [inv_le_iff_one_le_mul₀ ht]; linarith
    have : t ^ theta p * v ≤ s * T := mul_le_mul this hvT hv hs.le
    linarith

/-! ### Rank bookkeeping -/

theorem rank_le_of_ker {A B : Mat d} (h : ∀ x, app A x = 0 → app B x = 0) :
    B.rank ≤ A.rank := by
  rw [rank_eq_range, rank_eq_range]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin B)
  have h3 : LinearMap.ker (Matrix.toEuclideanLin A) ≤
      LinearMap.ker (Matrix.toEuclideanLin B) := fun x hx => h x hx
  have := Submodule.finrank_mono h3
  omega

theorem rank_lt_of_ker {A B : Mat d} (h : ∀ x, app A x = 0 → app B x = 0) {z : Vec d}
    (hz : app B z = 0) (hz' : app A z ≠ 0) : B.rank < A.rank := by
  rw [rank_eq_range, rank_eq_range]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin B)
  have h3 : LinearMap.ker (Matrix.toEuclideanLin A) <
      LinearMap.ker (Matrix.toEuclideanLin B) :=
    lt_of_le_of_ne (fun x hx => h x hx) fun e => hz' (by
      have : z ∈ LinearMap.ker (Matrix.toEuclideanLin B) := hz
      rw [← e] at this; exact this)
  have := Submodule.finrank_lt_finrank_of_lt h3
  omega

theorem ker_pre_succ {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) (i : Fin n)
    (x : Vec d) (h : app (gram (pre c (i.val + 1)) a) x = 0) :
    app (gram (pre c i) a) x = 0 := by
  have h1 := quad_gram_mono (pre_mono hc (show i.val ≤ i.val + 1 by omega)) a x
  rw [quad_zero_of_app h] at h1
  exact app_zero_of_quad (pre_nonneg hc i)
    (le_antisymm h1 (quad_gram_nonneg (pre_nonneg hc i) a x))

theorem ker_of_app {c : Fin n → ℝ} {a : Fin n → Vec d} (hc : ∀ i, 0 ≤ c i) {x : Vec d}
    (h : app (gram c a) x = 0) : ∀ i, 0 < c i → ⟪a i, x⟫ = 0 := fun i hi =>
  (mul_eq_zero.1 (term_zero hc (quad_zero_of_app h) i)).resolve_left hi.ne'

theorem inR_mono {c c' : Fin n → ℝ} {a : Fin n → Vec d} (h : ∀ i, c i ≤ c' i) {b : Vec d}
    (hb : InR c a b) : InR c' a b :=
  fun z hz => hb z fun i hi => hz i (hi.trans_le (h i))

theorem rank_succ_le {c : Fin n → ℝ} (a : Fin n → Vec d) (i : Fin n) :
    (gram (pre c (i.val + 1)) a).rank ≤ (gram (pre c i) a).rank + 1 := by
  rw [rank_eq_range, rank_eq_range, gram_pre_succ]
  set V := LinearMap.range (Matrix.toEuclideanLin (gram (pre c i) a))
  have hle : LinearMap.range (Matrix.toEuclideanLin (gram (pre c i) a + outer (c i) (a i))) ≤
      V ⊔ Submodule.span ℝ {a i} := by
    rintro _ ⟨x, rfl⟩
    change app _ x ∈ _
    rw [app_add, app_outer]
    exact Submodule.add_mem_sup ⟨x, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h3 : ∀ v : Vec d, finrank ℝ (Submodule.span ℝ {v}) ≤ 1 := by
    intro v
    by_cases h0 : v = 0
    · rw [h0, Submodule.span_singleton_eq_bot.2 rfl]; simp
    · exact (finrank_span_singleton h0).le
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_add_le_finrank_add_finrank V _).trans (Nat.add_le_add_left (h3 _) _))

theorem rank_succ_in {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} (i : Fin n)
    (hin : InR (pre c i) a (a i)) :
    (gram (pre c (i.val + 1)) a).rank = (gram (pre c i) a).rank := by
  refine le_antisymm (rank_le_of_ker fun x hx => ?_) (rank_le_of_ker (ker_pre_succ hc a i))
  rw [gram_pre_succ, app_add, hx, app_outer, hin x (ker_of_app (pre_nonneg hc i) hx)]
  simp

theorem rank_succ_out {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} (i : Fin n)
    (hi : 0 < c i) (hout : ¬ InR (pre c i) a (a i)) :
    (gram (pre c i) a).rank + 1 ≤ (gram (pre c (i.val + 1)) a).rank := by
  obtain ⟨z, hz, hbz⟩ := exists_ker (pre_nonneg hc i) hout
  refine rank_lt_of_ker (ker_pre_succ hc a i) hz fun h => ?_
  have := quad_zero_of_app h
  rw [gram_pre_succ, quad_add, quad_zero_of_app hz, quad_outer, hbz] at this
  linarith

theorem rank_pre_zero (c : Fin n → ℝ) (a : Fin n → Vec d) : (gram (pre c 0) a).rank = 0 := by
  have : gram (pre c 0) a = 0 := by simp [gram, pre, outer]
  rw [this, Matrix.rank_zero]

theorem rank_pre_le (c : Fin n → ℝ) (a : Fin n → Vec d) :
    ∀ m, m ≤ n → (gram (pre c m) a).rank ≤ m := by
  intro m
  induction m with
  | zero => intro _; rw [rank_pre_zero]
  | succ m ih =>
    intro hm
    exact (rank_succ_le (c := c) a ⟨m, hm⟩).trans (Nat.succ_le_succ (ih (by omega)))

/-! ### Potential bounds -/

theorem eig_inR {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} (s : Spec c a)
    {j : Fin d} (hj : s.μ j ≠ 0) : InR c a (s.e j) :=
  inR_of_sol hc (x := (s.μ j)⁻¹ • s.e j) (by
    rw [app_vsmul, s.eig, smul_smul, inv_mul_cancel₀ hj, one_smul])

theorem eig_eq_quad {c : Fin n → ℝ} {a : Fin n → Vec d} (s : Spec c a) (j : Fin d) :
    s.μ j = quad (gram c a) (s.e j) := by rw [quad_gram, s.μ_eq]

theorem log_eig_le {μ r U : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hU : μ ≤ U) :
    log ((μ + r) / r) ≤ log (1 + U / r) := by
  refine log_le_log (by positivity) ?_
  rw [add_div, div_self hr.ne', add_comm]
  gcongr

theorem psi_le_rank {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {r U : ℝ}
    (hr : 0 < r) (hU : ∀ x, quad (gram c a) x ≤ U * ‖x‖ ^ 2) :
    psi c a r ≤ (gram c a).rank * log (1 + U / r) := by
  obtain ⟨s⟩ := nonempty_spec hc a
  rw [psi_spec s hr, ← s.eff_zero, eff, sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : s.μ j = 0
  · simp [hj, hr.ne']
  · simp only [hj, ite_false, add_zero, div_self hj, one_mul]
    refine log_eig_le (s.nonneg j) hr ?_
    rw [eig_eq_quad]; simpa using hU (s.e j)

theorem psi_le_deff {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {r U : ℝ}
    (hr : 0 < r) (hU0 : 0 ≤ U) (hU : ∀ x, quad (gram c a) x ≤ U * ‖x‖ ^ 2) :
    psi c a r ≤ 2 * deff (gram c a) r * (1 + log (1 + U / r)) := by
  obtain ⟨s⟩ := nonempty_spec hc a
  rw [psi_spec s hr, s.deff_eq_sum hr, mul_sum, sum_mul]
  have hΛ : 0 ≤ log (1 + U / r) := log_nonneg (by
    have : 0 ≤ U / r := by positivity
    linarith)
  refine sum_le_sum fun j _ => ?_
  have hμ := s.nonneg j
  have hμU : s.μ j ≤ U := by rw [eig_eq_quad]; simpa using hU (s.e j)
  have hden : 0 < s.μ j + r := by linarith
  have hf : 0 ≤ s.μ j / (s.μ j + r) := by positivity
  rcases le_or_gt (s.μ j) r with h | h
  · have h1 := log_le_sub_one_of_pos (show 0 < (s.μ j + r) / r by positivity)
    have e : (s.μ j + r) / r - 1 = s.μ j / r := by field_simp; ring
    rw [e] at h1
    have h2 : s.μ j / r ≤ 2 * (s.μ j / (s.μ j + r)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hr hden]; nlinarith
    nlinarith
  · have h1 := log_eig_le hμ hr hμU
    have h2 : 1 ≤ 2 * (s.μ j / (s.μ j + r)) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]; linarith
    nlinarith

theorem arho_lower {k : ℕ} (hk : 1 ≤ k) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (a : Fin n → Vec d) (h0 : 0 < adaptiveRho k (gram c a)) {L : ℝ} (hL : 0 < L)
    (hlow : ∀ x, InR c a x → L * ‖x‖ ^ 2 ≤ quad (gram c a) x) :
    L ≤ 3 * k * adaptiveRho k (gram c a) := by
  obtain ⟨hdeff, hrank⟩ := deff_arho_eq hk hc a h0
  set r := adaptiveRho k (gram c a)
  obtain ⟨s⟩ := nonempty_spec hc a
  have hrank' : 3 * (k : ℝ) + 1 ≤ (gram c a).rank := by
    have : 3 * k < (gram c a).rank := by exact_mod_cast hrank
    exact_mod_cast this
  have hLr : 0 < L + r := by linarith
  have key : ((gram c a).rank : ℝ) * (L / (L + r)) ≤ deff (gram c a) r := by
    rw [← s.eff_zero, eff, sum_mul, s.deff_eq_sum h0]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : s.μ j = 0
    · simp [hj]
    · simp only [hj, ite_false, add_zero, div_self hj, one_mul]
      have hμ : L ≤ s.μ j := by
        rw [eig_eq_quad]; simpa using hlow _ (eig_inR hc s hj)
      rw [div_le_div_iff₀ hLr (by linarith)]; nlinarith
  rw [hdeff, ← mul_div_assoc, div_le_iff₀ hLr] at key
  nlinarith

/-- Comparing the pseudoinverse with a small ridge. -/
theorem invQuad_ge_half {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {L : ℝ}
    (hL : 0 < L) (hlow : ∀ x, InR c a x → L * ‖x‖ ^ 2 ≤ quad (gram c a) x) {b : Vec d}
    (hb : InR c a b) : pinvQuad (gram c a) b ≤ 2 * invQuad (shift (gram c a) L) b := by
  obtain ⟨x, hxR, hx⟩ := exists_sol hc hb
  rw [(psd_gram hc a).pinv_eq hx]
  have h1 := (isRidge_gram hc a hL).le_invQuad b ((1 / 2 : ℝ) • x)
  rw [quad_vsmul, quad_shift, real_inner_smul_right] at h1
  have h2 := hlow x hxR
  have h3 : quad (gram c a) x = ⟪b, x⟫ := by rw [quad, hx, real_inner_comm]
  rw [h3] at h1 h2
  linarith

end RidgeLewis.AdaptAux
