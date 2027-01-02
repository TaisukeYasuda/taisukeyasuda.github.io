import GibbsLewis.Common

/-! # Gaussian integrals for the precision `Q(s) = ∑ i, s i • u i u iᵀ` -/

namespace GibbsLewis

open MeasureTheory Real Finset

variable {n d : ℕ}

/-- `Q(s) x = ∑ i, s i ⟨u i, x⟩ u i`. -/
def prec (u : Fin n → Vec d) (s : Fin n → ℝ) (x : Vec d) : Vec d :=
  ∑ i, (s i * dot (u i) x) • u i

/-- Unnormalized Gaussian density. -/
noncomputable def gdens (u : Fin n → Vec d) (s : Fin n → ℝ) (x : Vec d) : ℝ :=
  exp (-(∑ i, s i * dot (u i) x ^ 2) / 2)

/-- Unnormalized Gaussian integral. -/
noncomputable def gint (u : Fin n → Vec d) (s : Fin n → ℝ) (f : Vec d → ℝ) : ℝ :=
  ∫ x, f x * gdens u s x

/-- `Q(s)` as a matrix. -/
def precMat (u : Fin n → Vec d) (s : Fin n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, s i • Matrix.vecMulVec (u i) (u i)

/-- `⟨a, Q(s)⁻¹ b⟩`. -/
noncomputable def gcov (u : Fin n → Vec d) (s : Fin n → ℝ) (a b : Vec d) : ℝ :=
  dot a ((precMat u s)⁻¹.mulVec b)

namespace GaussAux

/-! ### Elementary facts about `dot` and `prec` -/

theorem dot_comm (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_self_nonneg (x : Vec d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem eq_zero_of_dot_self {x : Vec d} (h : dot x x ≤ 0) : x = 0 := by
  have h0 : dot x x = 0 := le_antisymm h (dot_self_nonneg x)
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (x k))).1 h0 k
    (Finset.mem_univ k)
  simpa using this

theorem dot_zero_right (x : Vec d) : dot x 0 = 0 := by simp [dot]

theorem dot_add_right (x y z : Vec d) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_smul_right (x y : Vec d) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_sum_right (x : Vec d) (f : Fin n → Vec d) :
    dot x (∑ i, f i) = ∑ i, dot x (f i) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem dot_prec (u : Fin n → Vec d) (s : Fin n → ℝ) (x y : Vec d) :
    dot x (prec u s y) = ∑ i, s i * dot (u i) x * dot (u i) y := by
  rw [prec, dot_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_smul_right, dot_comm x]
  ring

theorem dot_prec_comm (u : Fin n → Vec d) (s : Fin n → ℝ) (x y : Vec d) :
    dot x (prec u s y) = dot y (prec u s x) := by
  rw [dot_prec, dot_prec]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_prec_self (u : Fin n → Vec d) (s : Fin n → ℝ) (x : Vec d) :
    dot x (prec u s x) = ∑ i, s i * dot (u i) x ^ 2 := by
  rw [dot_prec]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem precMat_apply (u : Fin n → Vec d) (s : Fin n → ℝ) (j k : Fin d) :
    precMat u s j k = ∑ i, s i * (u i j * u i k) := by
  simp [precMat, Matrix.sum_apply, Matrix.vecMulVec_apply]

theorem precMat_mulVec (u : Fin n → Vec d) (s : Fin n → ℝ) (x : Vec d) :
    (precMat u s).mulVec x = prec u s x := by
  funext j
  simp only [Matrix.mulVec, dotProduct, precMat_apply, prec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, dot, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `Q(s)⁻¹ b`. -/
noncomputable def sol (u : Fin n → Vec d) (s : Fin n → ℝ) (b : Vec d) : Vec d :=
  (precMat u s)⁻¹.mulVec b

theorem gcov_eq (u : Fin n → Vec d) (s : Fin n → ℝ) (a b : Vec d) :
    gcov u s a b = dot a (sol u s b) := rfl

theorem gdens_pos (u : Fin n → Vec d) (s : Fin n → ℝ) (x : Vec d) : 0 < gdens u s x :=
  exp_pos _

theorem continuous_dot (a : Vec d) : Continuous fun x : Vec d => dot a x := by
  unfold dot; fun_prop

theorem continuous_gdens (u : Fin n → Vec d) (s : Fin n → ℝ) : Continuous (gdens u s) := by
  unfold gdens dot; fun_prop

theorem gint_one (u : Fin n → Vec d) (s : Fin n → ℝ) :
    gint u s (fun _ => 1) = ∫ x, gdens u s x := by
  simp [gint]

section
variable {u : Fin n → Vec d} {w : Fin n → ℝ} {s : Fin n → ℝ}

/-! ### Coercivity and invertibility -/

theorem exists_coercive (hF : IsFrame u w) (hs : ∀ i, 0 < s i) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Vec d, c * dot x x ≤ ∑ i, s i * dot (u i) x ^ 2 := by
  set W : ℝ := 1 + ∑ i, w i / s i with hW
  have hnn : ∀ i, 0 ≤ w i / s i := fun i => (div_pos (hF.pos i) (hs i)).le
  have hWpos : 0 < W := by
    have : 0 ≤ ∑ i, w i / s i := Finset.sum_nonneg fun i _ => hnn i
    linarith
  have hle : ∀ i, w i ≤ W * s i := by
    intro i
    rw [← div_le_iff₀ (hs i)]
    have : w i / s i ≤ ∑ i, w i / s i :=
      Finset.single_le_sum (f := fun i => w i / s i) (fun i _ => hnn i) (Finset.mem_univ i)
    linarith
  refine ⟨1 / W, by positivity, fun x => ?_⟩
  rw [one_div, inv_mul_le_iff₀ hWpos, ← hF.iso x x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_right (hle i) (sq_nonneg (dot (u i) x))
  nlinarith

theorem eq_zero_of_prec (hF : IsFrame u w) (hs : ∀ i, 0 < s i) {x : Vec d}
    (h : dot x (prec u s x) ≤ 0) : x = 0 := by
  obtain ⟨c, hc, hle⟩ := exists_coercive hF hs
  rw [dot_prec_self] at h
  apply eq_zero_of_dot_self
  have := (hle x).trans h
  by_contra hcon
  push Not at hcon
  have := mul_pos hc hcon
  linarith

theorem isUnit_det (hF : IsFrame u w) (hs : ∀ i, 0 < s i) : IsUnit (precMat u s).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, hQ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  rw [precMat_mulVec] at hQ
  exact hv (eq_zero_of_prec hF hs (by rw [hQ, dot_zero_right]))

theorem prec_sol (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (b : Vec d) :
    prec u s (sol u s b) = b := by
  rw [← precMat_mulVec, sol, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det hF hs),
    Matrix.one_mulVec]

theorem sol_prec (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (x : Vec d) :
    sol u s (prec u s x) = x := by
  rw [← precMat_mulVec, sol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det hF hs),
    Matrix.one_mulVec]

theorem gcov_comm' (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (a b : Vec d) :
    gcov u s a b = gcov u s b a := by
  rw [gcov_eq, gcov_eq]
  conv_lhs => rw [← prec_sol hF hs a]
  conv_rhs => rw [← prec_sol hF hs b]
  rw [dot_comm (prec u s _), dot_comm (prec u s _), dot_prec_comm]

theorem gcov_self_nonneg (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (a : Vec d) :
    0 ≤ gcov u s a a := by
  obtain ⟨c, hc, hle⟩ := exists_coercive hF hs
  rw [gcov_eq]
  nth_rw 1 [← prec_sol hF hs a]
  rw [dot_comm, dot_prec_self]
  exact (mul_nonneg hc.le (dot_self_nonneg _)).trans (hle _)

theorem gcov_self_pos (hF : IsFrame u w) (hs : ∀ i, 0 < s i) {a : Vec d} (ha : a ≠ 0) :
    0 < gcov u s a a := by
  rw [gcov_eq]
  by_contra h
  push Not at h
  have h' : dot (sol u s a) (prec u s (sol u s a)) ≤ 0 := by
    rwa [prec_sol hF hs, dot_comm]
  have h0 := eq_zero_of_prec hF hs h'
  apply ha
  rw [← prec_sol hF hs a, h0]
  simp [prec, dot]

/-! ### Integrability -/

theorem integrable_iso {c : ℝ} (hc : 0 < c) :
    Integrable fun x : Vec d => exp (-c * dot x x) := by
  have h : (fun x : Vec d => exp (-c * dot x x)) = fun x => ∏ k, exp (-c * x k ^ 2) := by
    funext x
    rw [← exp_sum, dot, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, volume_pi]
  exact Integrable.fintype_prod (f := fun _ (t : ℝ) => exp (-c * t ^ 2))
    fun _ => integrable_exp_neg_mul_sq hc

theorem poly_le_exp {c : ℝ} (hc : 0 < c) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (1 + q) ^ k ≤ (c⁻¹ ^ k * k.factorial * exp c) * exp (c * q) := by
  have h1 : (0 : ℝ) ≤ c * (1 + q) := by positivity
  have h2 := Real.pow_div_factorial_le_exp _ h1 k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf] at h2
  have h3 : (1 + q) ^ k = c⁻¹ ^ k * (c * (1 + q)) ^ k := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [h3]
  calc c⁻¹ ^ k * (c * (1 + q)) ^ k ≤ c⁻¹ ^ k * (exp (c * (1 + q)) * k.factorial) := by
        gcongr
    _ = _ := by rw [mul_add, mul_one, exp_add]; ring

theorem integrable_gint' (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (f : Vec d → ℝ)
    (hf : Measurable f) (C : ℝ) (k : ℕ) (hb : ∀ x, |f x| ≤ C * (1 + dot x x) ^ k) :
    Integrable fun x => f x * gdens u s x := by
  obtain ⟨c, hc, hle⟩ := exists_coercive hF hs
  set e : ℝ := c / 4 with he
  have hepos : 0 < e := by positivity
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 0)
    simpa [dot] using this
  refine Integrable.mono' ((integrable_iso (d := d) hepos).const_mul
    (C * (e⁻¹ ^ k * k.factorial * exp e)))
    (hf.mul (continuous_gdens u s).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hq := dot_self_nonneg x
  have hg : gdens u s x ≤ exp (-(2 * e) * dot x x) := by
    apply exp_le_exp.2
    have := hle x
    rw [he]
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gdens_pos u s x)]
  calc |f x| * gdens u s x
      ≤ (C * ((e⁻¹ ^ k * k.factorial * exp e) * exp (e * dot x x))) *
          exp (-(2 * e) * dot x x) := by
        apply mul_le_mul _ hg (gdens_pos u s x).le (by positivity)
        exact (hb x).trans (mul_le_mul_of_nonneg_left (poly_le_exp hepos k hq) hC)
    _ = C * (e⁻¹ ^ k * k.factorial * exp e) *
          (exp (e * dot x x) * exp (-(2 * e) * dot x x)) := by ring
    _ = _ := by rw [← exp_add]; congr 2; ring

theorem integrable_gdens (hF : IsFrame u w) (hs : ∀ i, 0 < s i) :
    Integrable (gdens u s) := by
  simpa using integrable_gint' hF hs (fun _ => 1) measurable_const 1 0 (by simp)

theorem mass_pos (hF : IsFrame u w) (hs : ∀ i, 0 < s i) : 0 < ∫ x, gdens u s x :=
  integral_exp_pos (integrable_gdens hF hs)

/-! ### Moment generating function of linear marginals -/

theorem mgf_gint (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (a : Vec d) (t : ℝ) :
    gint u s (fun x => exp (t * dot a x)) =
      (∫ x, gdens u s x) * exp (gcov u s a a * t ^ 2 / 2) := by
  set y := sol u s a with hy
  have hcross : ∀ x, ∑ i, s i * dot (u i) x * dot (u i) y = dot a x := by
    intro x
    rw [← dot_prec, hy, prec_sol hF hs, dot_comm]
  have hβ : ∑ i, s i * dot (u i) y ^ 2 = gcov u s a a := by
    rw [← dot_prec_self, hy, prec_sol hF hs, dot_comm, gcov_eq]
  have key : ∀ x, exp (t * dot a x) * gdens u s x =
      gdens u s (x + (-t) • y) * exp (gcov u s a a * t ^ 2 / 2) := by
    intro x
    have hshift : ∑ i, s i * dot (u i) (x + (-t) • y) ^ 2 =
        (∑ i, s i * dot (u i) x ^ 2) - 2 * t * (∑ i, s i * dot (u i) x * dot (u i) y) +
          t ^ 2 * ∑ i, s i * dot (u i) y ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dot_add_right, dot_smul_right]
      ring
    unfold gdens
    rw [← exp_add, ← exp_add, hshift, hcross, hβ]
    congr 1
    ring
  unfold gint
  simp_rw [key]
  rw [integral_mul_const, integral_add_right_eq_self (gdens u s)]

/-- The normalized Gaussian probability measure. -/
noncomputable def gmeas (u : Fin n → Vec d) (s : Fin n → ℝ) : Measure (Vec d) :=
  volume.withDensity fun x => ENNReal.ofReal (gdens u s x / ∫ x, gdens u s x)

theorem integral_gmeas (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (f : Vec d → ℝ) :
    ∫ x, f x ∂gmeas u s = gint u s f / ∫ x, gdens u s x := by
  rw [gmeas, integral_withDensity_eq_integral_toReal_smul
    ((continuous_gdens u s).measurable.div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), gint, ← integral_div]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (div_pos (gdens_pos u s x) (mass_pos hF hs)).le, smul_eq_mul]
  ring

open ProbabilityTheory in
theorem map_gmeas (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (a : Vec d) :
    (gmeas u s).map (dot a) = gaussianReal 0 (gcov u s a a).toNNReal := by
  have : IsFiniteMeasure (gmeas u s) :=
    isFiniteMeasure_withDensity_ofReal ((integrable_gdens hF hs).div_const _).hasFiniteIntegral
  have hZ := (mass_pos hF hs).ne'
  have hmgf : mgf id (gaussianReal 0 (gcov u s a a).toNNReal) = mgf (dot a) (gmeas u s) := by
    rw [mgf_id_gaussianReal]
    funext t
    rw [mgf, integral_gmeas hF hs, mgf_gint hF hs, mul_div_cancel_left₀ _ hZ,
      Real.coe_toNNReal _ (gcov_self_nonneg hF hs a), zero_mul, zero_add]
  have hc : complexMGF id (gaussianReal 0 (gcov u s a a).toNNReal) =
      complexMGF (dot a) (gmeas u s) := by
    funext z
    exact eqOn_complexMGF_of_mgf hmgf (by simp)
  rw [Measure.ext_of_complexMGF_eq (continuous_dot a).measurable.aemeasurable
    aemeasurable_id hc.symm, Measure.map_id]

end

/-! ### One-dimensional Gaussian moments -/

open ProbabilityTheory in
theorem std_moment {r : ℝ} (hr : 0 < r) :
    ∫ x, |x| ^ r ∂gaussianReal 0 1 = gaussMoment r := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun x : ℝ => gaussianPDFReal 0 1 x • |x| ^ r) =
      fun x => (√(2 * π))⁻¹ * (|x| ^ r * exp (-(1 / 2) * |x| ^ (2 : ℝ))) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, rpow_two, sq_abs]
    rw [mul_assoc, mul_comm (exp _)]
    congr 3
    ring
  rw [h, integral_const_mul,
    integral_comp_abs (f := fun x => x ^ r * exp (-(1 / 2) * x ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) one_half_pos]
  have hpow : (1 / 2 : ℝ) ^ (-(r + 1) / 2) = 2 ^ (r / 2) * √2 := by
    rw [show -(r + 1) / 2 = -(r / 2 + 1 / 2) by ring, rpow_neg (by norm_num),
      rpow_add (by norm_num), ← sqrt_eq_rpow, one_div (2 : ℝ), inv_rpow (by norm_num),
      sqrt_inv, ← mul_inv, inv_inv]
  rw [hpow, gaussMoment, sqrt_mul (by norm_num)]
  have h2 : √2 ≠ 0 := by positivity
  field_simp

open ProbabilityTheory in
theorem gauss_moment {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) :
    ∫ x, |x| ^ r ∂gaussianReal 0 β.toNNReal = β ^ (r / 2) * gaussMoment r := by
  have hmap : (gaussianReal 0 1).map (√β * ·) = gaussianReal 0 β.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hβ, Real.coe_toNNReal _ hβ]
  have hm : Measurable fun x : ℝ => |x| ^ r := by fun_prop
  rw [← hmap, integral_map (measurable_const_mul _).aemeasurable hm.aestronglyMeasurable]
  have h : ∀ x : ℝ, |√β * x| ^ r = β ^ (r / 2) * |x| ^ r := by
    intro x
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_rpow (sqrt_nonneg _) (abs_nonneg _),
      sqrt_eq_rpow, ← rpow_mul hβ]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, std_moment hr]

theorem gaussMoment_zero : gaussMoment 0 = 1 := by
  rw [gaussMoment, zero_div, rpow_zero, zero_add, Gamma_one_half_eq, one_mul,
    div_self (sqrt_pos.2 pi_pos).ne']

theorem gaussMoment_add_two' (r : ℝ) (hr : -1 < r) :
    gaussMoment (r + 2) = (r + 1) * gaussMoment r := by
  have hpos : 0 < (r + 1) / 2 := by linarith
  unfold gaussMoment
  rw [show (r + 2) / 2 = r / 2 + 1 by ring, show (r + 2 + 1) / 2 = (r + 1) / 2 + 1 by ring,
    rpow_add_one two_ne_zero, Gamma_add_one hpos.ne']
  ring

end GaussAux

section
variable {u : Fin n → Vec d} {w : Fin n → ℝ} {s : Fin n → ℝ}

theorem gint_one_pos (hF : IsFrame u w) (hs : ∀ i, 0 < s i) : 0 < gint u s fun _ => 1 := by
  rw [GaussAux.gint_one]
  exact GaussAux.mass_pos hF hs

theorem integrable_gint (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (f : Vec d → ℝ)
    (hf : Measurable f) (C : ℝ) (k : ℕ) (hb : ∀ x, |f x| ≤ C * (1 + dot x x) ^ k) :
    Integrable fun x => f x * gdens u s x :=
  GaussAux.integrable_gint' hF hs f hf C k hb

theorem gcov_comm (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (a b : Vec d) :
    gcov u s a b = gcov u s b a :=
  GaussAux.gcov_comm' hF hs a b

theorem gcov_pos (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (i : Fin n) :
    0 < gcov u s (u i) (u i) := by
  refine GaussAux.gcov_self_pos hF hs fun h => ?_
  have := hF.unit i
  rw [h, GaussAux.dot_zero_right] at this
  exact zero_ne_one this

/-- `⟨v, S v⟩ = ∑ i, s i ⟨u i, S v⟩²`. -/
theorem gcov_energy (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (v : Vec d) :
    gcov u s v v = ∑ i, s i * gcov u s (u i) v ^ 2 := by
  simp only [GaussAux.gcov_eq]
  rw [← GaussAux.dot_prec_self, GaussAux.prec_sol hF hs, GaussAux.dot_comm]

/-- `⟨v, S v⟩ = ∑ i, w i ⟨u i, v⟩ ⟨u i, S v⟩`. -/
theorem gcov_expand (hF : IsFrame u w) (v : Vec d) :
    gcov u s v v = ∑ i, w i * dot (u i) v * gcov u s (u i) v :=
  (hF.iso v _).symm

/-- The regression coefficient does not depend on `s i`. -/
theorem gcov_ratio_update (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (i : Fin n) (v : Vec d)
    (r : ℝ) (hr : 0 < r) :
    gcov u (Function.update s i r) (u i) v / gcov u (Function.update s i r) (u i) (u i) =
      gcov u s (u i) v / gcov u s (u i) (u i) := by
  set s' := Function.update s i r with hs'
  have hs'pos : ∀ j, 0 < s' j := by
    intro j
    by_cases hj : j = i
    · rw [hj, hs', Function.update_self]; exact hr
    · rw [hs', Function.update_of_ne hj]; exact hs j
  have hβ := gcov_pos hF hs i
  rw [gcov_comm hF hs'pos (u i) v, gcov_comm hF hs (u i) v]
  simp only [GaussAux.gcov_eq] at hβ ⊢
  set y := GaussAux.sol u s (u i) with hy
  set c : ℝ := 1 + (r - s i) * dot (u i) y with hc
  have hQ : prec u s' y = c • u i := by
    have hdiff : prec u s' y = prec u s y + ((r - s i) * dot (u i) y) • u i := by
      have : ∀ j, (s' j * dot (u j) y) • u j = (s j * dot (u j) y) • u j +
          if j = i then ((r - s i) * dot (u i) y) • u i else 0 := by
        intro j
        by_cases hj : j = i
        · rw [hj, hs', Function.update_self, ite_eq_left rfl, ← add_smul]
          congr 1
          ring
        · rw [hs', Function.update_of_ne hj, ite_eq_right hj, add_zero]
      unfold prec
      simp_rw [this]
      rw [Finset.sum_add_distrib]
      simp
    rw [hdiff, hy, GaussAux.prec_sol hF hs, hc, add_smul, one_smul]
  have hsol : y = c • GaussAux.sol u s' (u i) := by
    rw [← GaussAux.sol_prec hF hs'pos y, hQ, GaussAux.sol, GaussAux.sol, Matrix.mulVec_smul]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [hsol, h0, zero_smul, GaussAux.dot_zero_right] at hβ
    exact lt_irrefl _ hβ
  rw [hsol, GaussAux.dot_smul_right, GaussAux.dot_smul_right, mul_div_mul_left _ _ hc0]

/-- Absolute moments of linear marginals. -/
theorem gint_moment (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (a : Vec d) (r : ℝ) (hr : 0 < r) :
    gint u s (fun x => |dot a x| ^ r) =
      gint u s (fun _ => 1) * (gcov u s a a ^ (r / 2) * gaussMoment r) := by
  have hm : Measurable fun x : ℝ => |x| ^ r := by fun_prop
  have h := GaussAux.gauss_moment (GaussAux.gcov_self_nonneg hF hs a) hr
  rw [← GaussAux.map_gmeas hF hs a,
    integral_map (GaussAux.continuous_dot a).measurable.aemeasurable hm.aestronglyMeasurable,
    GaussAux.integral_gmeas hF hs, div_eq_iff (GaussAux.mass_pos hF hs).ne'] at h
  rw [h, GaussAux.gint_one, mul_comm]

theorem measurable_gcov (u : Fin n → Vec d) (a b : Vec d) :
    Measurable fun s : Fin n → ℝ => gcov u s a b := by
  have hQ : Continuous fun s : Fin n → ℝ => precMat u s := by
    refine continuous_matrix fun j k => ?_
    simp only [GaussAux.precMat_apply]
    fun_prop
  have hdet : Measurable fun s : Fin n → ℝ => (precMat u s).det⁻¹ :=
    hQ.matrix_det.measurable.inv
  have hadj : Measurable fun s : Fin n → ℝ => dot a ((precMat u s).adjugate.mulVec b) :=
    ((GaussAux.continuous_dot a).comp
      (hQ.matrix_adjugate.matrix_mulVec continuous_const)).measurable
  have h : (fun s : Fin n → ℝ => gcov u s a b) = fun s =>
      (precMat u s).det⁻¹ * dot a ((precMat u s).adjugate.mulVec b) := by
    funext s
    rw [gcov, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, GaussAux.dot_smul_right]
  rw [h]
  exact hdet.mul hadj

end

theorem gaussMoment_two : gaussMoment 2 = 1 := by
  have h := GaussAux.gaussMoment_add_two' 0 (by norm_num)
  rw [GaussAux.gaussMoment_zero] at h
  norm_num at h
  exact h

theorem gaussMoment_four : gaussMoment 4 = 3 := by
  have h := GaussAux.gaussMoment_add_two' 2 (by norm_num)
  rw [gaussMoment_two] at h
  norm_num at h
  exact h

theorem gaussMoment_add_two (r : ℝ) (hr : -1 < r) : gaussMoment (r + 2) = (r + 1) * gaussMoment r :=
  GaussAux.gaussMoment_add_two' r hr

end GibbsLewis
