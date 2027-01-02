import GibbsLewis.LowerMain

/-! # A sharper moment bound from the test function `z (1 + |z|)^(p/2 - 1)` -/

namespace GibbsLewis.LowerAux

open MeasureTheory Real Set

/-- Damping factor `(1 + t)^(p/2 - 1)`. -/
noncomputable def damp (p t : ℝ) : ℝ := (1 + t) ^ (p / 2 - 1)

noncomputable def soft (p z : ℝ) : ℝ := z * damp p |z|

noncomputable def dsoft (p z : ℝ) : ℝ := damp p |z| * ((1 + p / 2 * |z|) / (1 + |z|))

theorem damp_pos (p : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < damp p t := rpow_pos_of_pos (by linarith) _

theorem damp_le_one {p t : ℝ} (hp2 : p ≤ 2) (ht : 0 ≤ t) : damp p t ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

theorem continuous_damp (p : ℝ) : Continuous fun z : ℝ => damp p |z| :=
  (continuous_const.add continuous_abs).rpow_const fun z =>
    Or.inl (by have := abs_nonneg z; show (1 : ℝ) + |z| ≠ 0; linarith)

theorem continuous_soft (p : ℝ) : Continuous (soft p) := continuous_id.mul (continuous_damp p)

theorem continuous_dsoft (p : ℝ) : Continuous (dsoft p) :=
  (continuous_damp p).mul ((continuous_const.add (continuous_const.mul continuous_abs)).div
    (continuous_const.add continuous_abs) fun z => by
      have := abs_nonneg z; show (1 : ℝ) + |z| ≠ 0; linarith)

theorem hasDerivAt_soft_pos (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s * (1 + s) ^ (p / 2 - 1))
      (damp p t * ((1 + p / 2 * t) / (1 + t))) t := by
  have hs : (0 : ℝ) < 1 + t := by linarith
  have h1 : HasDerivAt (fun s : ℝ => (1 + s) ^ (p / 2 - 1))
      (1 * (p / 2 - 1) * (1 + t) ^ (p / 2 - 1 - 1)) t :=
    ((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl hs.ne')
  refine ((hasDerivAt_id' t).fun_mul h1).congr_deriv ?_
  rw [rpow_sub_one hs.ne' (p / 2 - 1), damp]
  generalize (1 + t) ^ (p / 2 - 1) = y
  field_simp
  ring

theorem piecewise_soft (p : ℝ) : Piecewise (soft p) (dsoft p) {0} := by
  refine ⟨continuous_soft p, countable_singleton _, fun z hz => ?_⟩
  rcases (show z ≠ 0 from hz).lt_or_gt with h | h
  · have h1 := (HasDerivAt.comp (h := fun s : ℝ => -s) z (hasDerivAt_soft_pos p (neg_pos.2 h))
      (hasDerivAt_id' z).fun_neg).fun_neg
    have h2 : soft p =ᶠ[nhds z] fun s => -(-s * (1 + -s) ^ (p / 2 - 1)) := by
      filter_upwards [eventually_lt_nhds h] with s hs
      rw [soft, damp, abs_of_neg hs]; ring
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [dsoft, abs_of_neg h]; ring
  · have h2 : soft p =ᶠ[nhds z] fun s => s * (1 + s) ^ (p / 2 - 1) := by
      filter_upwards [eventually_gt_nhds h] with s hs
      rw [soft, damp, abs_of_pos hs]
    rw [dsoft, abs_of_pos h]
    exact (hasDerivAt_soft_pos p h).congr_of_eventuallyEq h2

theorem good1_soft {p : ℝ} (hp2 : p ≤ 2) : Good1 (soft p) := by
  refine ⟨(continuous_soft p).measurable, 1, fun z => ?_⟩
  have h0 := abs_nonneg z
  rw [soft, abs_mul, abs_of_pos (damp_pos p h0), one_mul]
  exact (mul_le_of_le_one_right h0 (damp_le_one hp2 h0)).trans (abs_le_one_add_sq z)

theorem good1_dsoft {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) : Good1 (dsoft p) := by
  refine Good1.of_bdd (continuous_dsoft p).measurable 1 fun z => ?_
  have h0 := abs_nonneg z
  have hd := damp_pos p h0
  have h1 : 0 ≤ (1 + p / 2 * |z|) / (1 + |z|) := by positivity
  have h2 : (1 + p / 2 * |z|) / (1 + |z|) ≤ 1 := by
    rw [div_le_one (by linarith)]; nlinarith
  rw [dsoft, abs_of_nonneg (mul_nonneg hd.le h1)]
  exact (mul_le_of_le_one_right hd.le h2).trans (damp_le_one hp2 h0)

/-- `4 θ (1-θ) t (2-t) ≤ (1-θ) + t`. -/
theorem deficit_aux {θ t : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) :
    4 * θ * (1 - θ) * t * (2 - t) ≤ (1 - θ) + t := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ θ = r ^ 2 := ⟨√θ, sqrt_nonneg _, (sq_sqrt hθ).symm⟩
  have hr1 : r ≤ 1 := by nlinarith
  have hq : 0 ≤ 1 - r ^ 2 := by linarith
  have key : 4 * r * (1 - r ^ 2) * (2 * r - 1) ≤ 1 := by
    rcases le_total (2 * r) 1 with h | h
    · have : 0 ≤ 4 * r * (1 - r ^ 2) * (1 - 2 * r) :=
        mul_nonneg (mul_nonneg (by positivity) hq) (by linarith)
      linarith
    · have a1 : (1 - r) * (2 * r - 1) ≤ 1 / 8 := by nlinarith [sq_nonneg (r - 3 / 4)]
      have a2 : 0 ≤ (1 - r) * (2 * r - 1) := mul_nonneg (by linarith) (by linarith)
      have a3 : 4 * r * (1 + r) ≤ 8 := by nlinarith
      calc 4 * r * (1 - r ^ 2) * (2 * r - 1)
          = (4 * r * (1 + r)) * ((1 - r) * (2 * r - 1)) := by ring
        _ ≤ 8 * (1 / 8) := mul_le_mul a3 a1 a2 (by norm_num)
        _ = 1 := by norm_num
  nlinarith [mul_nonneg hq (sq_nonneg (1 - 2 * r * t)), mul_le_mul_of_nonneg_right key ht]

/-- The scalar inequality behind the certificate. -/
theorem soft_scalar {p t : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (ht : 0 < t) :
    7 / 8 ≤ damp p t * ((1 + p / 2 * t) / (1 + t)) + (t ^ p - (t * damp p t) ^ 2) := by
  set θ := 2 - p with hθdef
  have hθ : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hs : (0 : ℝ) < 1 + t := by linarith
  have hA : (0 : ℝ) < 2 + θ * t := by positivity
  have hB : (0 : ℝ) < (1 - θ) + θ * t := by
    rcases hθ.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h ht; linarith
  have hP : 0 ≤ 1 + p / 2 * t := by positivity
  -- lower bound on the derivative
  have hy : 2 / (2 + θ * t) ≤ damp p t := by
    have h1 := bernoulli hs.le (show 0 ≤ θ / 2 by linarith) (show θ / 2 ≤ 1 by linarith)
    have e : damp p t = ((1 + t) ^ (θ / 2))⁻¹ := by
      rw [damp, ← rpow_neg hs.le]; congr 1; rw [hθdef]; ring
    rw [e, div_le_iff₀ hA, inv_mul_eq_div, le_div_iff₀ (rpow_pos_of_pos hs _)]
    linarith
  have D1 : (2 + p * t) / ((1 + t) * (2 + θ * t)) ≤ damp p t * ((1 + p / 2 * t) / (1 + t)) := by
    calc (2 + p * t) / ((1 + t) * (2 + θ * t))
        = 2 / (2 + θ * t) * ((1 + p / 2 * t) / (1 + t)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (by positivity)
  -- lower bound on `t^p - f^2`
  have htp : t ^ p * t ^ θ = t ^ 2 := by
    rw [← rpow_add ht, hθdef, add_sub_cancel, rpow_two]
  have htθ : 0 < t ^ θ := rpow_pos_of_pos ht _
  have hsθ : 0 < (1 + t) ^ θ := rpow_pos_of_pos hs _
  have htp0 : 0 < t ^ p := rpow_pos_of_pos ht _
  have hy2 : damp p t ^ 2 = ((1 + t) ^ θ)⁻¹ := by
    rw [damp, ← rpow_natCast, ← rpow_mul hs.le, ← rpow_neg hs.le]; congr 1; rw [hθdef]; push_cast; ring
  have hratio : t ^ θ * ((1 + t) ^ θ)⁻¹ ≤ (1 - θ) + θ * (t / (1 + t)) := by
    rw [← div_eq_mul_inv, ← div_rpow ht.le hs.le]
    exact bernoulli (by positivity) hθ hθ1
  have hf2 : (t * damp p t) ^ 2 = t ^ p * (t ^ θ * ((1 + t) ^ θ)⁻¹) := by
    rw [mul_pow, hy2, ← htp]; ring
  have D2 : θ * t ^ p / (1 + t) ≤ t ^ p - (t * damp p t) ^ 2 := by
    rw [hf2]
    have := mul_le_mul_of_nonneg_left hratio htp0.le
    have e : θ * t ^ p / (1 + t) = t ^ p - t ^ p * ((1 - θ) + θ * (t / (1 + t))) := by
      field_simp; ring
    linarith
  have hlow : t ^ 2 / ((1 - θ) + θ * t) ≤ t ^ p := by
    rw [div_le_iff₀ hB, ← htp]
    exact mul_le_mul_of_nonneg_left (bernoulli ht.le hθ hθ1) htp0.le
  have D3 : θ * (t ^ 2 / ((1 - θ) + θ * t)) / (1 + t) ≤ θ * t ^ p / (1 + t) := by gcongr
  -- the rational inequality
  have D4 : 7 / 8 ≤ (2 + p * t) / ((1 + t) * (2 + θ * t)) +
      θ * (t ^ 2 / ((1 - θ) + θ * t)) / (1 + t) := by
    have e : (2 + p * t) / ((1 + t) * (2 + θ * t)) + θ * (t ^ 2 / ((1 - θ) + θ * t)) / (1 + t)
        = 1 - θ * (1 - θ) * t * (2 - t) / ((1 + t) * (2 + θ * t) * ((1 - θ) + θ * t)) := by
      have hpθ : p = 2 - θ := by rw [hθdef]; ring
      rw [hpθ]; field_simp; ring
    rw [e]
    have : θ * (1 - θ) * t * (2 - t) / ((1 + t) * (2 + θ * t) * ((1 - θ) + θ * t)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := deficit_aux hθ hθ1 ht.le
      have h2 : (1 - θ) + t ≤ (1 + t) * ((1 - θ) + θ * t) := by
        nlinarith [mul_nonneg hθ (sq_nonneg t)]
      have h3 : 2 * ((1 + t) * ((1 - θ) + θ * t)) ≤ (1 + t) * (2 + θ * t) * ((1 - θ) + θ * t) := by
        nlinarith [mul_nonneg (mul_nonneg hθ ht.le) (mul_nonneg hs.le hB.le)]
      linarith
    linarith
  linarith

theorem soft_cert {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (z s : ℝ) :
    (7 / 8 : ℝ) ≤ 1 * |z| ^ p + 1 / 4 * (s * s) + (dsoft p z - soft p z * s) := by
  have amgm : soft p z * s ≤ soft p z ^ 2 + 1 / 4 * (s * s) := by
    nlinarith [sq_nonneg (soft p z - s / 2)]
  have main : 7 / 8 ≤ dsoft p z + (|z| ^ p - soft p z ^ 2) := by
    have e : soft p z ^ 2 = (|z| * damp p |z|) ^ 2 := by rw [soft, mul_pow, mul_pow, sq_abs]
    rw [e, dsoft]
    rcases (abs_nonneg z).eq_or_lt with h | h
    · rw [← h, zero_rpow (by linarith)]; norm_num [damp]
    · exact soft_scalar hp hp2 h
  linarith

end GibbsLewis.LowerAux
