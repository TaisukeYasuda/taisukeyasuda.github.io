import GibbsLewis.Common

namespace GibbsLewis

open MeasureTheory Real

variable {n d : ℕ}

namespace ReduceAux

open Matrix

/-! ### Inner products and Gram matrices -/

lemma dot_eq (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

lemma dot_comm (x y : Vec d) : dot x y = dot y x := dotProduct_comm x y

lemma dot_smul_left (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y :=
  smul_dotProduct c x y

lemma dot_smul_right (c : ℝ) (x y : Vec d) : dot x (c • y) = c * dot x y :=
  dotProduct_smul c x y

lemma dot_self_nonneg (x : Vec d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_mulVec (L : Matrix (Fin d) (Fin d) ℝ) (x y : Vec d) :
    dot x (L *ᵥ y) = dot (Lᵀ *ᵥ x) y := by
  rw [dot_eq, dot_eq, mulVec_transpose, dotProduct_mulVec]

lemma continuous_dot (v : Vec d) : Continuous fun x => dot v x := by
  unfold dot
  fun_prop

lemma lewisGram_apply (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (k l : Fin d) :
    lewisGram p a w k l = ∑ j, w j ^ (1 - 2 / p) * (a j k * a j l) := by
  simp [lewisGram, Matrix.sum_apply, vecMulVec_apply]

lemma lewisGram_isHermitian (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) :
    (lewisGram p a w).IsHermitian := by
  refine IsHermitian.ext fun k l => ?_
  simp only [star_trivial, lewisGram_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dot_lewisGram (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (x y : Vec d) :
    dot x (lewisGram p a w *ᵥ y) =
      ∑ j, w j ^ (1 - 2 / p) * dot (a j) x * dot (a j) y := by
  simp only [lewisGram, dot_eq, sum_mulVec, dotProduct_sum, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm x]
  ring

/-! ### Whitening a positive definite matrix -/

lemma exists_whitening {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian) (hdet : H.det ≠ 0)
    (hnn : ∀ x, 0 ≤ dot x (H *ᵥ x)) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ, Lᵀ * H * L = 1 := by
  have hpos : ∀ i, 0 < hH.eigenvalues i := by
    intro i
    have h0 : 0 ≤ hH.eigenvalues i := by
      rw [hH.eigenvalues_eq i]
      simpa [dot_eq] using hnn (hH.eigenvectorBasis i)
    have hne : hH.eigenvalues i ≠ 0 := by
      rw [hH.det_eq_prod_eigenvalues] at hdet
      simpa using Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i)
    exact lt_of_le_of_ne h0 hne.symm
  set U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU : Uᵀ * H * U = diagonal hH.eigenvalues := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set s : Fin d → ℝ := fun i => (√(hH.eigenvalues i))⁻¹
  refine ⟨U * diagonal s, ?_⟩
  calc (U * diagonal s)ᵀ * H * (U * diagonal s)
      = diagonal s * (Uᵀ * H * U) * diagonal s := by
        simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = 1 := by
        rw [hU, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        have hs : 0 < √(hH.eigenvalues i) := sqrt_pos.2 (hpos i)
        have hsq := mul_self_sqrt (hpos i).le
        simp only [s]
        field_simp
        nlinarith

lemma inv_eq_of_whitening {H L : Matrix (Fin d) (Fin d) ℝ} (h : Lᵀ * H * L = 1) :
    H⁻¹ = L * Lᵀ := by
  apply inv_eq_right_inv
  rw [Matrix.mul_assoc] at h
  rw [← Matrix.mul_assoc]
  exact mul_eq_one_comm.1 h

/-! ### Linear change of variables -/

lemma change_of_var {L : Matrix (Fin d) (Fin d) ℝ} (hL : L.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Vec d → ℝ,
      (∫ x, g (L *ᵥ x)) = c * ∫ x, g x ∧
        (Integrable (fun x => g (L *ᵥ x)) ↔ Integrable g) := by
  have hu : IsUnit L.det := isUnit_iff_ne_zero.2 hL
  let e : Vec d ≃ₗ[ℝ] Vec d :=
    { L.mulVecLin with
      invFun := fun x => L⁻¹ *ᵥ x
      left_inv := fun x => by
        change L⁻¹ *ᵥ (L *ᵥ x) = x
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      right_inv := fun x => by
        change L *ᵥ (L⁻¹ *ᵥ x) = x
        rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] }
  let m : Vec d ≃ᵐ Vec d := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hc : 0 < |(L.det)⁻¹| := abs_pos.2 (inv_ne_zero hL)
  have hmap : Measure.map m volume = ENNReal.ofReal |(L.det)⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hL
  refine ⟨_, hc, fun g => ⟨?_, ?_⟩⟩
  · calc (∫ x, g (L *ᵥ x)) = ∫ y, g y ∂Measure.map m volume := (integral_map_equiv m g).symm
      _ = _ := by rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  · have hi : Integrable g (Measure.map m volume) ↔ Integrable (fun x => g (L *ᵥ x)) :=
      integrable_map_equiv (μ := volume) m g
    rw [← hi, hmap]
    exact integrable_smul_measure (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top

/-! ### Lewis coordinates -/

lemma exists_coords (p : ℝ) (hp : 0 < p) {a : Fin n → Vec d} {w : Fin n → ℝ}
    (h : IsLewisWeights p a w) :
    ∃ (L : Matrix (Fin d) (Fin d) ℝ) (u : Fin n → Vec d), L.det ≠ 0 ∧ IsFrame u w ∧
      ∀ i x, |dot (a i) (L *ᵥ x)| ^ p = w i * |dot (u i) x| ^ p := by
  obtain ⟨L, hL⟩ := exists_whitening (lewisGram_isHermitian p a w) h.det_ne_zero fun x => by
    rw [dot_lewisGram]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [mul_assoc]
    exact mul_nonneg (rpow_nonneg (h.pos j).le _) (mul_self_nonneg _)
  set s : Fin n → ℝ := fun i => w i ^ p⁻¹ with hs_def
  have hs : ∀ i, 0 < s i := fun i => rpow_pos_of_pos (h.pos i) _
  let u : Fin n → Vec d := fun i => (s i)⁻¹ • (Lᵀ *ᵥ a i)
  have key : ∀ i x, dot (a i) (L *ᵥ x) = s i * dot (u i) x := by
    intro i x
    rw [dot_mulVec, dot_smul_left, ← mul_assoc, mul_inv_cancel₀ (hs i).ne', one_mul]
  have hsp : ∀ i, s i ^ p = w i := fun i => rpow_inv_rpow (h.pos i).le hp.ne'
  have hss : ∀ i, s i * s i = w i ^ (2 / p) := by
    intro i
    simp only [s]
    rw [← rpow_add (h.pos i)]
    congr 1
    ring
  refine ⟨L, u, det_ne_zero_of_left_inverse hL, ⟨h.pos, fun i => ?_, fun x y => ?_⟩, fun i x => ?_⟩
  · have hq : dot (a i) ((lewisGram p a w)⁻¹ *ᵥ a i) = (s i * s i) * dot (u i) (u i) := by
      rw [inv_eq_of_whitening hL, ← mulVec_mulVec, dot_mulVec]
      simp only [u, dot_smul_left, dot_smul_right]
      have := (hs i).ne'
      field_simp
    have hfix := h.fixed i
    rw [hq] at hfix
    have hnn : 0 ≤ (s i * s i) * dot (u i) (u i) :=
      mul_nonneg (mul_self_nonneg _) (dot_self_nonneg _)
    have h2 : (s i * s i) * dot (u i) (u i) = s i * s i := by
      rw [← rpow_rpow_inv hnn (show p / 2 ≠ 0 by positivity), ← hfix, hss]
      congr 1
      rw [inv_div]
    exact mul_left_cancel₀ (mul_pos (hs i) (hs i)).ne' (h2.trans (mul_one _).symm)
  · have hxy : dot (L *ᵥ x) (lewisGram p a w *ᵥ (L *ᵥ y)) = dot x y := by
      rw [dot_comm, dot_mulVec, mulVec_mulVec, mulVec_mulVec, hL, one_mulVec, dot_comm]
    rw [← hxy, dot_lewisGram]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : w i ^ (1 - 2 / p) * (s i * s i) = w i := by
      rw [hss, ← rpow_add (h.pos i), sub_add_cancel, rpow_one]
    rw [key, key]
    conv_lhs => rw [← hw]
    ring
  · rw [key, abs_mul, abs_of_pos (hs i), mul_rpow (hs i).le (abs_nonneg _), hsp]

lemma energy_coords {p : ℝ} {a u : Fin n → Vec d} {w : Fin n → ℝ}
    {L : Matrix (Fin d) (Fin d) ℝ}
    (hk : ∀ i x, |dot (a i) (L *ᵥ x)| ^ p = w i * |dot (u i) x| ^ p) (x : Vec d) :
    energy p a (L *ᵥ x) = frameEnergy p u w x :=
  Finset.sum_congr rfl fun i _ => hk i x

lemma continuous_abs_dot_rpow {p : ℝ} (hp : 0 < p) (v : Vec d) :
    Continuous fun x => |dot v x| ^ p :=
  (continuous_dot v).abs.rpow_const fun _ => Or.inr hp.le

lemma abs_dot_le {v : Vec d} (hv : dot v v = 1) (x : Vec d) : |dot v x| ≤ 1 + dot x x := by
  have hcs : dot v x ^ 2 ≤ dot v v * dot x x := by
    simpa [dot, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x
  rw [hv, one_mul] at hcs
  have h0 := dot_self_nonneg x
  rw [← sq_abs] at hcs
  nlinarith [abs_nonneg (dot v x), sq_nonneg (|dot v x| - 1)]

lemma integrable_moment (p : ℝ) (hp : 0 < p) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) (i : Fin n) :
    Integrable fun x => |dot (u i) x| ^ p * exp (-frameEnergy p u w x) := by
  refine integrable_frame_mul p hp hF _ (continuous_abs_dot_rpow hp _).measurable 1 ⌈p⌉₊
    fun x => ?_
  have h1 : 1 ≤ 1 + dot x x := by linarith [dot_self_nonneg x]
  rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _), one_mul, ← rpow_natCast]
  exact (rpow_le_rpow (abs_nonneg _) (abs_dot_le (hF.unit i) x) hp.le).trans
    (rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil p))

/-! ### Gaussian moments at `p = 2` -/

lemma frameEnergy_two {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w) :
    frameEnergy 2 u w = fun x => dot x x := by
  funext x
  rw [← hF.iso x x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rpow_two, sq_abs]
  ring

/-- The integrand `t^k exp(-t²)`. -/
noncomputable def gm (k : ℕ) (t : ℝ) : ℝ := t ^ k * exp (-(t ^ 2))

lemma integrable_gm (k : ℕ) : Integrable (gm k) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := k) one_pos
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp [gm]

lemma integral_gm_zero : ∫ t, gm 0 t = √π := by
  simpa [gm] using integral_gaussian 1

lemma integral_gm_one : ∫ t, gm 1 t = 0 := by
  have h := Measure.integral_comp_mul_left (gm 1) (-1)
  have h' : (fun t => gm 1 (-1 * t)) = fun t => -gm 1 t := by
    funext t; simp [gm]
  rw [h', integral_neg] at h
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at h
  linarith

lemma integral_gm_two : ∫ t, gm 2 t = √π / 2 := by
  have h := integral_comp_abs (f := fun t : ℝ => t ^ (2 : ℝ) * exp (-t ^ (2 : ℝ)))
  rw [integral_rpow_mul_exp_neg_rpow two_pos (by norm_num),
    show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at h
  simp only [rpow_two, sq_abs] at h
  unfold gm
  rw [h]
  ring

/-- Exponent of coordinate `m` in the monomial `x i * x j`. -/
def ex (i j m : Fin d) : ℕ := (if m = i then 1 else 0) + (if m = j then 1 else 0)

lemma prod_gm_zero (x : Vec d) : exp (-dot x x) = ∏ m, gm 0 (x m) := by
  simp only [gm, pow_zero, one_mul, ← exp_sum, dot, Finset.sum_neg_distrib, sq]

lemma prod_gm_ex (i j : Fin d) (x : Vec d) :
    x i * x j * exp (-dot x x) = ∏ m, gm (ex i j m) (x m) := by
  have h1 : ∀ k : Fin d, ∏ m, x m ^ (if m = k then 1 else 0) = x k := by
    intro k
    simp
  rw [prod_gm_zero]
  simp only [gm, ex, pow_add, Finset.prod_mul_distrib, h1, pow_zero, one_mul]

lemma integrable_pair (i j : Fin d) :
    Integrable fun x : Vec d => x i * x j * exp (-dot x x) := by
  simp only [prod_gm_ex]
  exact Integrable.fintype_prod (f := fun m => gm (ex i j m)) fun m => integrable_gm _

lemma integral_gauss : ∫ x : Vec d, exp (-dot x x) = ∏ _m : Fin d, √π := by
  simp only [prod_gm_zero]
  rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin d => gm 0)]
  simp only [integral_gm_zero]

lemma integral_pair (i j : Fin d) :
    ∫ x : Vec d, x i * x j * exp (-dot x x) =
      (if i = j then 1 / 2 else 0) * ∏ _m : Fin d, √π := by
  simp only [prod_gm_ex]
  rw [integral_fintype_prod_volume_eq_prod (fun m => gm (ex i j m))]
  split_ifs with hij
  · subst hij
    have : ∀ m, ∫ t, gm (ex i i m) t = (if m = i then (1 / 2 : ℝ) else 1) * √π := by
      intro m
      by_cases hm : m = i
      · simp [ex, hm, integral_gm_two]; ring
      · simp [ex, hm, integral_gm_zero]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  · rw [zero_mul]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [ex, hij, integral_gm_one]

lemma expand_sq (v x : Vec d) :
    dot v x ^ 2 * exp (-dot x x) =
      ∑ i, ∑ j, v i * v j * (x i * x j * exp (-dot x x)) := by
  rw [sq, show dot v x * dot v x = ∑ i, ∑ j, (v i * x i) * (v j * x j) from
    Finset.sum_mul_sum _ _ _ _]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma integral_sq (v : Vec d) :
    ∫ x : Vec d, dot v x ^ 2 * exp (-dot x x) = dot v v * (1 / 2) * ∏ _m : Fin d, √π := by
  simp only [expand_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_pair i j).const_mul _]
  have : ∀ i, ∫ x : Vec d, ∑ j, v i * v j * (x i * x j * exp (-dot x x)) =
      v i * v i * (1 / 2) * ∏ _m : Fin d, √π := by
    intro i
    rw [integral_finsetSum _ fun j _ => (integrable_pair i j).const_mul _]
    simp only [integral_const_mul, integral_pair, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [this, ← Finset.sum_mul]
  rfl

end ReduceAux

open ReduceAux

/-- Change to Lewis coordinates. -/
theorem exists_frame_of_lewis (p : ℝ) (hp : 0 < p) {a : Fin n → Vec d} {w : Fin n → ℝ}
    (h : IsLewisWeights p a w) :
    ∃ u : Fin n → Vec d, IsFrame u w ∧
      ∀ i, gibbsScore p a i = w i * gibbsExp (frameEnergy p u w) (fun x => |dot (u i) x| ^ p) := by
  obtain ⟨L, u, hL, hF, hk⟩ := exists_coords p hp h
  obtain ⟨c, hc, hcv⟩ := change_of_var hL
  refine ⟨u, hF, fun i => ?_⟩
  have h1 := (hcv fun x => |dot (a i) x| ^ p * exp (-energy p a x)).1
  have h2 := (hcv fun x => exp (-energy p a x)).1
  simp only [hk, energy_coords hk, mul_assoc, integral_const_mul] at h1 h2
  unfold gibbsScore gibbsExp
  rw [← mul_div_mul_left _ _ hc.ne', ← h1, ← h2, mul_div_assoc]

/-- The Gibbs measure in the main theorem is well defined. -/
theorem integrable_energy_of_lewis (p : ℝ) (hp : 0 < p) {a : Fin n → Vec d} {w : Fin n → ℝ}
    (h : IsLewisWeights p a w) (i : Fin n) :
    Integrable (fun x => exp (-energy p a x)) ∧
      Integrable (fun x => |dot (a i) x| ^ p * exp (-energy p a x)) := by
  obtain ⟨L, u, hL, hF, hk⟩ := exists_coords p hp h
  obtain ⟨c, hc, hcv⟩ := change_of_var hL
  constructor
  · rw [← (hcv _).2]
    simp only [energy_coords hk]
    exact integrable_frame p hp hF
  · rw [← (hcv _).2]
    simp only [hk, energy_coords hk, mul_assoc]
    exact (integrable_moment p hp hF i).const_mul _

/-- At `p = 2` the scores agree exactly. -/
theorem score_two {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w) (v : Vec d)
    (hv : dot v v = 1) :
    2 * gibbsExp (frameEnergy 2 u w) (fun x => |dot v x| ^ (2 : ℝ)) = 1 := by
  unfold gibbsExp
  simp only [frameEnergy_two hF, rpow_two, sq_abs, integral_sq, integral_gauss, hv]
  have : (∏ _m : Fin d, √π) ≠ 0 := by positivity
  field_simp

set_option linter.unusedVariables false in
/-- Sanity check: the standard basis with unit weights satisfies `IsLewisWeights`. -/
theorem isLewisWeights_std (p : ℝ) (hp : 0 < p) (d : ℕ) :
    IsLewisWeights p (fun i : Fin d => (Pi.single i 1 : Vec d)) (fun _ => 1) := by
  have hG : lewisGram p (fun i : Fin d => (Pi.single i 1 : Vec d)) (fun _ => 1) = 1 := by
    ext k l
    rw [lewisGram_apply]
    simp [Pi.single_apply, Matrix.one_apply]
  refine ⟨fun _ => one_pos, by simp [hG], fun i => ?_⟩
  rw [hG, inv_one, Matrix.one_mulVec]
  simp [dot, Pi.single_apply]

end GibbsLewis
