import RidgeLewis.Basic

/-! # Existence and uniqueness of ridge Lewis weights (Proposition 2.1)

For `p ≤ 2` we use that `T` is a contraction in logarithmic coordinates. For `p > 2` we maximize
the dual objective `log det M(v) - ϑ ∑ v i` over a box of weights, and get uniqueness from the
antitonicity of the map from Gram coefficients to inverse quadratic forms. -/

namespace RidgeLewis.ExistAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w w' : Fin n → ℝ}

theorem p_pos (hs : Setting p lam a) : 0 < p := lt_of_lt_of_le one_pos hs.one_le

theorem ridge_M (hs : Setting p lam a) (hw : ∀ i, 0 ≤ w i) :
    IsRidge (rho p lam) (M p lam a w) :=
  isRidge_gram (fun i => rpow_nonneg (hw i) _) a (rho_pos hs.lam_pos)

theorem q_pos (hs : Setting p lam a) (hw : ∀ i, 0 ≤ w i) (i : Fin n) : 0 < q p lam a w i :=
  (ridge_M hs hw).invQuad_pos (hs.ne_zero i)

theorem theta_mul (hp : 0 < p) : theta p * (p / 2) = p / 2 - 1 := by
  unfold theta
  field_simp

theorem abs_theta_mul (hp : 0 < p) : |theta p| * (p / 2) = |p / 2 - 1| := by
  rw [← theta_mul hp, abs_mul, abs_of_pos (by positivity : 0 < p / 2)]

/-! ### Contraction in log coordinates -/

theorem coeff_le {x y r θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |log x - log y| ≤ r) :
    y ^ θ ≤ exp (|θ| * r) * x ^ θ := by
  rw [rpow_def_of_pos hx, rpow_def_of_pos hy, ← exp_add, exp_le_exp]
  have h1 : θ * (log y - log x) ≤ |θ| * r := by
    calc θ * (log y - log x) ≤ |θ * (log y - log x)| := le_abs_self _
      _ = |θ| * |log x - log y| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |θ| * r := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  linarith

theorem log_q_le (hs : Setting p lam a) (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, |log (w i) - log (w' i)| ≤ r) (i : Fin n) :
    log (q p lam a w i) ≤ |theta p| * r + log (q p lam a w' i) := by
  have hc : 1 ≤ exp (|theta p| * r) := one_le_exp (by positivity)
  have hM : ∀ x, quad (M p lam a w') x ≤ exp (|theta p| * r) * quad (M p lam a w) x := by
    intro x
    rw [quad_M, quad_M, mul_add, Finset.mul_sum]
    apply add_le_add
    · refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (coeff_le (hw j) (hw' j) (h j)) (sq_nonneg _)
    · exact le_mul_of_one_le_left (mul_nonneg (rho_pos hs.lam_pos).le (sq_nonneg _)) hc
  have hq : q p lam a w i ≤ exp (|theta p| * r) * q p lam a w' i :=
    invQuad_le_mul (ridge_M hs fun j => (hw' j).le) (ridge_M hs fun j => (hw j).le)
      (exp_pos _) hM (a i)
  have := log_le_log (q_pos hs (fun j => (hw j).le) i) hq
  rwa [log_mul (exp_pos _).ne' (q_pos hs (fun j => (hw' j).le) i).ne', log_exp] at this

theorem contraction_aux (hs : Setting p lam a) (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, 0 < w' i) {ζ : ℝ} (hζ : 1 ≤ ζ)
    (h : ∀ i, w' i / ζ ≤ w i ∧ w i ≤ ζ * w' i) (i : Fin n) :
    q p lam a w i ^ (p / 2) ≤ ζ ^ |p / 2 - 1| * q p lam a w' i ^ (p / 2) := by
  have hζ0 : 0 < ζ := lt_of_lt_of_le one_pos hζ
  have hp := p_pos hs
  have hlog : ∀ j, |log (w j) - log (w' j)| ≤ log ζ := by
    intro j
    obtain ⟨h1, h2⟩ := h j
    have h1' := log_le_log (div_pos (hw' j) hζ0) h1
    have h2' := log_le_log (hw j) h2
    rw [log_div (hw' j).ne' hζ0.ne'] at h1'
    rw [log_mul hζ0.ne' (hw' j).ne'] at h2'
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have key := log_q_le hs hw hw' (log_nonneg hζ) hlog i
  rw [← abs_theta_mul hp, rpow_def_of_pos (q_pos hs (fun j => (hw j).le) i),
    rpow_def_of_pos (q_pos hs (fun j => (hw' j).le) i),
    rpow_def_of_pos hζ0, ← exp_add, exp_le_exp]
  nlinarith

/-! ### `p ≤ 2`: Banach fixed point in log coordinates -/

/-- The map `T` in logarithmic coordinates. -/
noncomputable def logT (p lam : ℝ) (a : Fin n → Vec d) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => p / 2 * log (q p lam a (fun j => exp (x j)) i)

theorem logT_le (hs : Setting p lam a) (hp2 : p ≤ 2) (x y : Fin n → ℝ) (i : Fin n) :
    logT p lam a x i ≤ 1 / 2 * dist x y + logT p lam a y i := by
  have hp := p_pos hs
  have key := log_q_le hs (w := fun j => exp (x j)) (w' := fun j => exp (y j))
    (fun j => exp_pos _) (fun j => exp_pos _) (r := dist x y) dist_nonneg
    (fun j => by
      rw [log_exp, log_exp, ← Real.dist_eq]
      exact dist_le_pi_dist x y j) i
  have hk : |theta p| * (p / 2) ≤ 1 / 2 := by
    rw [abs_theta_mul hp, abs_le]
    constructor <;> linarith [hs.one_le]
  have hd : 0 ≤ dist x y := dist_nonneg
  unfold logT
  have h1 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ p / 2)
  have h2 := mul_le_mul_of_nonneg_right hk hd
  linarith

theorem contracting_logT (hs : Setting p lam a) (hp2 : p ≤ 2) :
    ContractingWith (1 / 2) (logT p lam a) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hK : (((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
  rw [hK, dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := logT_le hs hp2 x y i
  have h2 := logT_le hs hp2 y x i
  rw [dist_comm] at h2
  constructor <;> linarith

theorem exists_of_le_two (hs : Setting p lam a) (hp2 : p ≤ 2) : ∃ w, IsRLW p lam a w := by
  have hfix := (contracting_logT hs hp2).fixedPoint_isFixedPt
  refine ⟨fun j => exp (ContractingWith.fixedPoint _ (contracting_logT hs hp2) j),
    fun i => exp_pos _, fun i => ?_⟩
  rw [rpow_def_of_pos (q_pos hs (fun j => (exp_pos _).le) i)]
  congr 1
  have := congrFun hfix i
  rw [← this, logT, mul_comm]

theorem isFixedPt_logT (hs : Setting p lam a) (h : IsRLW p lam a w) :
    Function.IsFixedPt (logT p lam a) (fun j => log (w j)) := by
  funext i
  have : (fun j => exp (log (w j))) = w := funext fun j => exp_log (h.pos j)
  simp only [logT, this]
  rw [← log_rpow (q_pos hs (fun j => (h.pos j).le) i), ← h.fixed i]

theorem unique_of_le_two (hs : Setting p lam a) (hp2 : p ≤ 2) (h : IsRLW p lam a w)
    (h' : IsRLW p lam a w') : w = w' := by
  have := (contracting_logT hs hp2).fixedPoint_unique' (isFixedPt_logT hs h) (isFixedPt_logT hs h')
  funext i
  rw [← exp_log (h.pos i), ← exp_log (h'.pos i)]
  exact congrArg exp (congrFun this i)

/-! ### Scalar facts for `p > 2` -/

theorem theta_pos (hp : 2 < p) : 0 < theta p := by
  unfold theta
  rw [sub_pos, div_lt_one (by linarith)]
  exact hp

theorem inv_exp_pos (hp : 2 < p) : 0 < 2 / p := div_pos two_pos (by linarith)

theorem rpow_theta_mul {x : ℝ} (hx : 0 ≤ x) : x ^ theta p * x ^ (2 / p) = x := by
  rw [← rpow_of_add_eq (w := 1) hx one_ne_zero (by unfold theta; ring), rpow_one]

theorem rpow_half_inv (hp : 2 < p) {x : ℝ} (hx : 0 ≤ x) : (x ^ (p / 2)) ^ (2 / p) = x := by
  have : p ≠ 0 := by linarith
  rw [← rpow_mul hx, show p / 2 * (2 / p) = 1 by field_simp, rpow_one]

theorem rpow_half_theta (hp : 2 < p) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (p / 2)) ^ theta p = x ^ (p / 2 - 1) := by
  rw [← rpow_mul hx, mul_comm, theta_mul (by linarith)]

/-- Tangent line inequality for the penalty `ϑ x`, as a function of `x ^ ϑ`. -/
theorem penalty_le (hp : 2 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    theta p * (y - x) ≤ (y ^ theta p - x ^ theta p) * y ^ (2 / p) := by
  have h1 := young_mass hp.le hx hy
  have h2 := rpow_theta_mul (p := p) hy
  have h3 : theta p * y + 2 / p * y = y := by unfold theta; ring
  rw [sub_mul, h2]
  linarith

/-- Products of increments of a strictly increasing power have positive sign. -/
theorem incr_pos {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    0 < (x - y) * (x ^ s - y ^ s) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (rpow_lt_rpow hx h hs))
  · exact mul_pos (sub_pos.2 h) (sub_pos.2 (rpow_lt_rpow hy h hs))

theorem pos_of_sign {s t b : ℝ} (h1 : 0 < s * t) (h2 : 0 < s * b) : 0 < t * b := by
  rcases mul_pos_iff.1 h1 with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact mul_pos ht ((mul_pos_iff_of_pos_left hs).1 h2)
  · rcases mul_pos_iff.1 h2 with ⟨hs', _⟩ | ⟨_, hb⟩
    · linarith
    · exact mul_pos_of_neg_of_neg ht hb

/-- If `x ≠ Q ^ (p/2)`, some point between them strictly improves the dual objective. -/
theorem exists_step (hp : 2 < p) {x Q U : ℝ} (hx : 0 ≤ x) (hQ : 0 < Q) (hxU : x ≤ U)
    (hkU : Q ^ (p / 2) ≤ U) (hne : x ≠ Q ^ (p / 2)) :
    ∃ y, 0 ≤ y ∧ y ≤ U ∧ 0 < 1 + (y ^ theta p - x ^ theta p) * Q ∧
      theta p * (y - x) < log (1 + (y ^ theta p - x ^ theta p) * Q) := by
  set k := Q ^ (p / 2) with hk
  have hk0 : 0 ≤ k := rpow_nonneg hQ.le _
  have hkq : k ^ (2 / p) = Q := rpow_half_inv hp hQ.le
  have hθ := theta_pos hp
  have hr := inv_exp_pos hp
  let Y : ℝ → ℝ := fun ε => x + ε * (k - x)
  let D : ℝ → ℝ := fun ε => 1 + (Y ε ^ theta p - x ^ theta p) * Q
  let B : ℝ → ℝ := fun ε => (k - x) * (Q / D ε - Y ε ^ (2 / p))
  have hY : Continuous Y := by fun_prop
  have hD : Continuous D :=
    continuous_const.add (((hY.rpow_const fun _ => Or.inr hθ.le).sub continuous_const).mul
      continuous_const)
  have hY0 : Y 0 = x := by simp [Y]
  have hD0 : D 0 = 1 := by simp [D, hY0]
  have hB : ContinuousAt B 0 :=
    continuousAt_const.mul ((continuousAt_const.div hD.continuousAt (by rw [hD0]; norm_num)).sub
      (hY.rpow_const fun _ => Or.inr hr.le).continuousAt)
  have hB0 : 0 < B 0 := by
    simp only [B, hD0, hY0, div_one]
    have := incr_pos hr hk0 hx (Ne.symm hne)
    rwa [hkq] at this
  have hev : ∀ᶠ ε in nhds (0 : ℝ), 0 < D ε ∧ 0 < B ε :=
    (hD.continuousAt.eventually_const_lt (u := 0) (by rw [hD0]; norm_num)).and
      (hB.eventually_const_lt hB0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := min 1 (δ / 2) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨hDε, hBε⟩ := hball (y := ε) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hYε0 : 0 ≤ Y ε := by simp only [Y]; nlinarith
  have hYεU : Y ε ≤ U := by simp only [Y]; nlinarith
  refine ⟨Y ε, hYε0, hYεU, hDε, ?_⟩
  have hdiff : Y ε - x = ε * (k - x) := by simp only [Y]; ring
  have hne' : Y ε ≠ x := by
    intro h
    rw [h, sub_self] at hdiff
    exact (mul_ne_zero hε0.ne' (sub_ne_zero.2 (Ne.symm hne))) hdiff.symm
  have hsign : 0 < (k - x) * (Y ε ^ theta p - x ^ theta p) := by
    have := incr_pos hθ hYε0 hx hne'
    rw [hdiff, mul_assoc] at this
    exact (mul_pos_iff_of_pos_left hε0).1 this
  have hgain := pos_of_sign hsign hBε
  have hlog := one_sub_inv_le_log_of_pos hDε
  have hpen := penalty_le hp hx hYε0
  have hid : 1 - (D ε)⁻¹ = (Y ε ^ theta p - x ^ theta p) * (Q / D ε) := by
    have hDne : D ε ≠ 0 := hDε.ne'
    have : D ε - 1 = (Y ε ^ theta p - x ^ theta p) * Q := by simp only [D]; ring
    field_simp
    linarith
  rw [hid] at hlog
  change _ < log (D ε)
  rw [mul_sub] at hgain
  linarith

/-! ### The dual objective -/

theorem sum_update_sub {β : Type*} [AddCommGroup β] (f : Fin n → ℝ → β) (v : Fin n → ℝ)
    (i : Fin n) (y : ℝ) :
    ∑ j, f j (Function.update v i y j) = (∑ j, f j (v j)) + (f i y - f i (v i)) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => f j (v j))
    (mem_univ i), Function.update_self]
  have : ∑ j ∈ univ.erase i, f j (Function.update v i y j) =
      ∑ j ∈ univ.erase i, f j (v j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  abel

theorem M_update (v : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    M p lam a (Function.update v i y) = M p lam a v +
      outer (y ^ theta p - v i ^ theta p) (a i) := by
  unfold M G shift gram
  rw [sum_update_sub (fun j t => outer (t ^ theta p) (a j))]
  simp only [outer, sub_smul]
  abel

/-- The dual objective `log det M(v) - ϑ ∑ v i`. -/
noncomputable def dual (p lam : ℝ) (a : Fin n → Vec d) (v : Fin n → ℝ) : ℝ :=
  log (M p lam a v).det - theta p * ∑ i, v i

theorem continuous_M (hp : 2 < p) : Continuous fun v : Fin n → ℝ => M p lam a v := by
  have h : Continuous fun v : Fin n → ℝ =>
      (∑ i, (v i ^ theta p) • Matrix.vecMulVec (a i).ofLp (a i).ofLp : Mat d) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun v : Fin n → ℝ => v i ^ theta p :=
      (continuous_apply i).rpow_const fun _ => Or.inr (theta_pos hp).le
    exact h1.smul (continuous_const (y := (Matrix.vecMulVec (a i).ofLp (a i).ofLp : Mat d)))
  exact h.add (continuous_const (y := rho p lam • (1 : Mat d)))

theorem continuousOn_dual (hs : Setting p lam a) (hp : 2 < p) (U : Fin n → ℝ) :
    ContinuousOn (dual p lam a) (Set.Icc 0 U) := by
  unfold dual
  refine ContinuousOn.sub ?_ ?_
  · exact (continuous_M hp).matrix_det.continuousOn.log fun v hv =>
      (ridge_M hs (w := v) hv.1).det_pos.ne'
  · have h : Continuous fun v : Fin n → ℝ => theta p * ∑ i, v i := by fun_prop
    exact h.continuousOn

theorem exists_of_gt_two (hs : Setting p lam a) (hp : 2 < p) : ∃ w, IsRLW p lam a w := by
  have hρ := rho_pos (p := p) hs.lam_pos
  let U : Fin n → ℝ := fun i => (‖a i‖ ^ 2 / rho p lam) ^ (p / 2)
  have hU : (0 : Fin n → ℝ) ≤ U := fun i => rpow_nonneg (by positivity) _
  obtain ⟨v, hv, hmax⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := U)).exists_isMaxOn
    ⟨0, le_rfl, hU⟩ (continuousOn_dual hs hp U)
  have hv0 : ∀ i, 0 ≤ v i := hv.1
  have hA := ridge_M hs hv0
  have hqU : ∀ i, q p lam a v i ^ (p / 2) ≤ U i := by
    intro i
    refine rpow_le_rpow (q_pos hs hv0 i).le ?_ (by linarith)
    rw [le_div_iff₀ hρ, mul_comm]
    exact hA.invQuad_le (a i)
  have hfix : ∀ i, v i = q p lam a v i ^ (p / 2) := by
    intro i
    by_contra hne
    obtain ⟨y, hy0, hyU, hD, hlt⟩ := exists_step hp (hv.1 i) (q_pos hs hv0 i) (hv.2 i)
      (hqU i) hne
    have hmem : Function.update v i y ∈ Set.Icc (0 : Fin n → ℝ) U := by
      constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simpa using hy0
      · rw [Function.update_of_ne hj]; exact hv.1 j
      · subst hj; simpa using hyU
      · rw [Function.update_of_ne hj]; exact hv.2 j
    have hle : dual p lam a (Function.update v i y) ≤ dual p lam a v := hmax hmem
    have hsum : ∑ j, Function.update v i y j = (∑ j, v j) + (y - v i) :=
      sum_update_sub (fun _ t => t) v i y
    unfold dual at hle
    rw [M_update, det_add_outer hA, hsum] at hle
    unfold q at hD hlt
    rw [log_mul hA.det_pos.ne' hD.ne'] at hle
    linarith
  exact ⟨v, fun i => by rw [hfix i]; exact rpow_pos_of_pos (q_pos hs hv0 i) _, hfix⟩

/-! ### Uniqueness for `p > 2` -/

/-- The bilinear form of `gram c a`. -/
noncomputable def bil (c : Fin n → ℝ) (a : Fin n → Vec d) (x y : Vec d) : ℝ :=
  ∑ i, c i * (⟪a i, x⟫ * ⟪a i, y⟫)

theorem inner_app_shift (c : Fin n → ℝ) (a : Fin n → Vec d) (ρ : ℝ) (x y : Vec d) :
    ⟪x, app (shift (gram c a) ρ) y⟫ = bil c a x y + ρ * ⟪x, y⟫ := by
  rw [app_shift, app_gram, inner_add_right, inner_sum, real_inner_smul_right, bil]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm x]
  ring

theorem bil_sub (c c' : Fin n → ℝ) (a : Fin n → Vec d) (ρ : ℝ) (x y : Vec d) :
    bil (fun i => c i - c' i) a x y =
      ⟪x, app (shift (gram c a) ρ) y⟫ - ⟪x, app (shift (gram c' a) ρ) y⟫ := by
  rw [inner_app_shift, inner_app_shift, add_sub_add_right_eq_sub, bil, bil, bil,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem app_smul (B : Mat d) (t : ℝ) (x : Vec d) : app B (t • x) = t • app B x :=
  map_smul _ _ _

theorem inner_inv_symm {ρ : ℝ} {B : Mat d} (hB : IsRidge ρ B) (x y : Vec d) :
    ⟪x, app B⁻¹ y⟫ = ⟪app B⁻¹ x, y⟫ := by
  conv_lhs => rw [← hB.app_inv x]
  rw [← hB.inner_symm, hB.app_inv]

theorem sum_invQuad_eq {ρ : ℝ} {B : Mat d} (hB : IsRidge ρ B)
    (e : OrthonormalBasis (Fin d) ℝ (Vec d)) (c : Fin n → ℝ) (a : Fin n → Vec d) :
    ∑ i, c i * invQuad B (a i) = ∑ j, bil c a (e j) (app B⁻¹ (e j)) := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold invQuad quad
  rw [← e.sum_inner_mul_inner (a i) (app B⁻¹ (a i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_inv_symm hB (a i), real_inner_comm (e j) (app B⁻¹ (a i))]

theorem two_le_aux {L X Y : ℝ} (hL : 0 < L) (hX : 0 ≤ X) (h : 1 ≤ Y * X) :
    2 ≤ L⁻¹ * X + L * Y := by
  have hX0 : 0 < X := lt_of_le_of_ne hX (by rintro rfl; simp at h; linarith)
  have h1 : 2 * L ≤ X + L ^ 2 * Y := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (X - L), mul_nonneg (sq_nonneg L) (sub_nonneg.2 h)]
  have : L⁻¹ * X + L * Y = (X + L ^ 2 * Y) / L := by field_simp
  rw [this, le_div_iff₀ hL]
  exact h1

/-- The map from coefficients to inverse quadratic forms is antitone. -/
theorem sum_diff_nonpos {c c' : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, 0 ≤ c' i)
    (a : Fin n → Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ i, (c i - c' i) *
      (invQuad (shift (gram c a) ρ) (a i) - invQuad (shift (gram c' a) ρ) (a i)) ≤ 0 := by
  obtain ⟨e, μ, hμ, he, -, -, -⟩ := exists_spectral hc a
  have hA := isRidge_gram hc a hρ
  have hB := isRidge_gram hc' a hρ
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, sum_invQuad_eq hA e, sum_invQuad_eq hB e, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun j _ => ?_
  set L := μ j + ρ with hLdef
  have hL : 0 < L := by have := hμ j; positivity
  have hAe : app (shift (gram c a) ρ) (e j) = L • e j := by rw [app_shift, he, add_smul]
  have hinv : app (shift (gram c a) ρ)⁻¹ (e j) = L⁻¹ • e j := by
    have : app (shift (gram c a) ρ) (L⁻¹ • e j) = e j := by
      rw [app_smul, hAe, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
    conv_lhs => rw [← this]
    exact hA.inv_app _
  rw [bil_sub c c' a ρ, bil_sub c c' a ρ, hA.app_inv, hB.app_inv, hA.inner_symm, hAe,
    real_inner_smul_left, hinv, app_smul, real_inner_smul_right, e.inner_eq_one]
  have hXY := hB.sq_inner_le (e j) (e j)
  rw [e.inner_eq_one, one_pow] at hXY
  have hX : 0 ≤ quad (shift (gram c' a) ρ) (e j) :=
    le_trans (by positivity) (hB.lower (e j))
  have := two_le_aux hL hX hXY
  unfold quad at this
  unfold invQuad quad at this
  linarith

theorem coeff_eq (hs : Setting p lam a) (hp : 2 < p) (h : IsRLW p lam a w) (i : Fin n) :
    w i ^ theta p = q p lam a w i ^ (p / 2 - 1) := by
  conv_lhs => rw [h.fixed i]
  exact rpow_half_theta hp (q_pos hs (fun j => (h.pos j).le) i).le

theorem unique_of_gt_two (hs : Setting p lam a) (hp : 2 < p) (h : IsRLW p lam a w)
    (h' : IsRLW p lam a w') : w = w' := by
  have hs0 : 0 < p / 2 - 1 := by linarith
  have hle := sum_diff_nonpos (c := fun i => w i ^ theta p) (c' := fun i => w' i ^ theta p)
    (fun i => rpow_nonneg (h.pos i).le _) (fun i => rpow_nonneg (h'.pos i).le _) a
    (rho_pos (p := p) hs.lam_pos)
  change ∑ i, (w i ^ theta p - w' i ^ theta p) * (q p lam a w i - q p lam a w' i) ≤ 0 at hle
  simp_rw [coeff_eq hs hp h, coeff_eq hs hp h'] at hle
  have hpos : ∀ i, q p lam a w i ≠ q p lam a w' i →
      0 < (q p lam a w i ^ (p / 2 - 1) - q p lam a w' i ^ (p / 2 - 1)) *
        (q p lam a w i - q p lam a w' i) := fun i hi => by
    rw [mul_comm]
    exact incr_pos hs0 (q_pos hs (fun j => (h.pos j).le) i).le
      (q_pos hs (fun j => (h'.pos j).le) i).le hi
  have hnn : ∀ i ∈ univ, 0 ≤ (q p lam a w i ^ (p / 2 - 1) - q p lam a w' i ^ (p / 2 - 1)) *
        (q p lam a w i - q p lam a w' i) := fun i _ => by
    by_cases hi : q p lam a w i = q p lam a w' i
    · simp [hi]
    · exact (hpos i hi).le
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm hle (Finset.sum_nonneg hnn))
  funext i
  rw [h.fixed i, h'.fixed i]
  by_contra hi
  exact (hpos i fun hh => hi (by rw [hh])).ne' (hz i (mem_univ i))

end RidgeLewis.ExistAux

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

/-- Proposition 2.1: existence. -/
theorem exists_rlw (hs : Setting p lam a) : ∃ w, IsRLW p lam a w :=
  (le_or_gt p 2).elim (ExistAux.exists_of_le_two hs) (ExistAux.exists_of_gt_two hs)

/-- Proposition 2.1: uniqueness. -/
theorem rlw_unique (hs : Setting p lam a) {w' : Fin n → ℝ} (h : IsRLW p lam a w)
    (h' : IsRLW p lam a w') : w = w' :=
  (le_or_gt p 2).elim (fun hp => ExistAux.unique_of_le_two hs hp h h')
    (fun hp => ExistAux.unique_of_gt_two hs hp h h')

/-- Proposition 2.1: contraction of the map `T`. -/
theorem contraction (hs : Setting p lam a) {w' : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, 0 < w' i) {ζ : ℝ} (hζ : 1 ≤ ζ)
    (h : ∀ i, w' i / ζ ≤ w i ∧ w i ≤ ζ * w' i) (i : Fin n) :
    q p lam a w i ^ (p / 2) ≤ ζ ^ |p / 2 - 1| * q p lam a w' i ^ (p / 2) :=
  ExistAux.contraction_aux hs hw hw' hζ h i

end RidgeLewis
