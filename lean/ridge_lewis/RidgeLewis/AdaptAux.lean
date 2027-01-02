import RidgeLewis.Mass
import RidgeLewis.Geom
import RidgeLewis.Exist

namespace RidgeLewis.AdaptAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ}

/-! ### Basic operator facts -/

theorem app_add (A B : Mat d) (x : Vec d) : app (A + B) x = app A x + app B x := by
  simp [app]

theorem app_smul (c : ℝ) (A : Mat d) (x : Vec d) : app (c • A) x = c • app A x := by
  simp [app]

theorem app_vadd (A : Mat d) (x y : Vec d) : app A (x + y) = app A x + app A y := by
  simp [app]

theorem app_vsub (A : Mat d) (x y : Vec d) : app A (x - y) = app A x - app A y := by
  simp [app]

theorem app_vsmul (A : Mat d) (c : ℝ) (x : Vec d) : app A (c • x) = c • app A x := by
  simp [app]

theorem app_vsum {ι : Type*} (A : Mat d) (s : Finset ι) (f : ι → Vec d) :
    app A (∑ i ∈ s, f i) = ∑ i ∈ s, app A (f i) := by
  simp [app]

theorem shift_zero (A : Mat d) : shift A 0 = A := by simp [shift]

theorem quad_vsmul (A : Mat d) (c : ℝ) (x : Vec d) : quad A (c • x) = c ^ 2 * quad A x := by
  simp only [quad, app_vsmul, real_inner_smul_left, real_inner_smul_right]; ring

/-- Symmetric positive semidefinite. -/
structure PSD (A : Mat d) : Prop where
  symm : ∀ x y, ⟪x, app A y⟫ = ⟪app A x, y⟫
  nonneg : ∀ x, 0 ≤ quad A x

theorem inner_gram (c : Fin n → ℝ) (a : Fin n → Vec d) (x y : Vec d) :
    ⟪x, app (gram c a) y⟫ = ∑ i, c i * ⟪a i, x⟫ * ⟪a i, y⟫ := by
  rw [app_gram, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm x (a i)]; ring

theorem quad_gram_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) (x : Vec d) :
    0 ≤ quad (gram c a) x := by
  rw [quad_gram]; exact sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)

theorem psd_gram {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) : PSD (gram c a) where
  symm x y := by
    rw [real_inner_comm y (app _ x), inner_gram, inner_gram]
    exact sum_congr rfl fun i _ => by ring
  nonneg := quad_gram_nonneg hc a

theorem psd_outer {c : ℝ} (hc : 0 ≤ c) (b : Vec d) : PSD (outer c b) where
  symm x y := by
    rw [app_outer, app_outer, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm b x, real_inner_comm y b]; ring
  nonneg x := by rw [quad_outer]; positivity

theorem PSD.add {A B : Mat d} (hA : PSD A) (hB : PSD B) : PSD (A + B) where
  symm x y := by rw [app_add, app_add, inner_add_right, inner_add_left, hA.symm, hB.symm]
  nonneg x := by rw [quad_add]; exact add_nonneg (hA.nonneg x) (hB.nonneg x)

theorem PSD.shift {A : Mat d} (hA : PSD A) {r : ℝ} (hr : 0 ≤ r) : PSD (shift A r) where
  symm x y := by
    rw [app_shift, app_shift, inner_add_right, inner_add_left, hA.symm,
      real_inner_smul_left, real_inner_smul_right]
  nonneg x := by
    rw [quad_shift]; exact add_nonneg (hA.nonneg x) (by positivity)

theorem quad_gram_mono {c c' : Fin n → ℝ} (h : ∀ i, c i ≤ c' i) (a : Fin n → Vec d)
    (x : Vec d) : quad (gram c a) x ≤ quad (gram c' a) x := by
  rw [quad_gram, quad_gram]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-! ### Pseudoinverse quadratic form -/

theorem PSD.expand {A : Mat d} (hA : PSD A) (x y : Vec d) :
    quad A (y - x) = quad A y - 2 * ⟪app A x, y⟫ + quad A x := by
  have h1 : ⟪x, app A y⟫ = ⟪app A x, y⟫ := hA.symm x y
  have h2 : ⟪y, app A x⟫ = ⟪app A x, y⟫ := real_inner_comm _ _
  simp only [quad, app_vsub, inner_sub_left, inner_sub_right, h1, h2]
  ring

theorem PSD.var_le {A : Mat d} (hA : PSD A) {b x : Vec d} (hx : app A x = b) (y : Vec d) :
    2 * ⟪b, y⟫ - quad A y ≤ ⟪b, x⟫ := by
  have h := hA.nonneg (y - x)
  rw [hA.expand, hx] at h
  have h2 : quad A x = ⟪b, x⟫ := by rw [quad, hx, real_inner_comm]
  linarith

theorem var_self {A : Mat d} {b x : Vec d} (hx : app A x = b) :
    2 * ⟪b, x⟫ - quad A x = ⟪b, x⟫ := by
  rw [quad, hx, real_inner_comm x b]; ring

theorem PSD.pinv_eq {A : Mat d} (hA : PSD A) {b x : Vec d} (hx : app A x = b) :
    pinvQuad A b = ⟪b, x⟫ := by
  apply le_antisymm
  · exact csSup_le ⟨_, x, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact hA.var_le hx y)
  · exact le_csSup ⟨⟪b, x⟫, by rintro _ ⟨y, rfl⟩; exact hA.var_le hx y⟩ ⟨x, var_self hx⟩

theorem PSD.le_pinv {A : Mat d} (hA : PSD A) {b x : Vec d} (hx : app A x = b) (y : Vec d) :
    2 * ⟪b, y⟫ - quad A y ≤ pinvQuad A b := by
  rw [hA.pinv_eq hx]; exact hA.var_le hx y

theorem pinv_of_ridge {r : ℝ} {A : Mat d} (hA : IsRidge r A) (b : Vec d) :
    pinvQuad A b = invQuad A b := by
  have hP : PSD A := ⟨hA.inner_symm, fun x =>
    le_trans (mul_nonneg hA.rho_pos.le (sq_nonneg _)) (hA.lower x)⟩
  rw [hP.pinv_eq (hA.app_inv b)]; rfl

theorem sq_le_of_var {u v Q : ℝ} (hv : 0 ≤ v) (h : ∀ t : ℝ, 2 * t * u - t ^ 2 * v ≤ Q) :
    u ^ 2 ≤ Q * v := by
  have hQ : 0 ≤ Q := by simpa using h 0
  rcases hv.eq_or_lt with hv0 | hv0
  · subst hv0
    by_cases hu : u = 0
    · simp [hu]
    · have := h ((Q + 1) / (2 * u))
      have e : 2 * ((Q + 1) / (2 * u)) * u = Q + 1 := by field_simp
      rw [e] at this; linarith
  · have := h (u / v)
    have e : 2 * (u / v) * u - (u / v) ^ 2 * v = u ^ 2 / v := by field_simp; ring
    rw [e, div_le_iff₀ hv0] at this
    exact this

theorem PSD.sq_inner_le {A : Mat d} (hA : PSD A) {b x : Vec d} (hx : app A x = b) (y : Vec d) :
    ⟪b, y⟫ ^ 2 ≤ pinvQuad A b * quad A y := by
  apply sq_le_of_var (hA.nonneg y)
  intro t
  have := hA.le_pinv hx (t • y)
  rw [quad_vsmul, real_inner_smul_right] at this
  linarith

theorem inner_sol_pos {A : Mat d} (hA : PSD A) {b x : Vec d} (hb : b ≠ 0) (hx : app A x = b) :
    0 < ⟪b, x⟫ := by
  have h := hA.sq_inner_le hx b
  rw [hA.pinv_eq hx, real_inner_self_eq_norm_sq] at h
  have h0 : 0 ≤ ⟪b, x⟫ := by
    have := hA.nonneg x; rwa [quad, hx, real_inner_comm] at this
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at h
    have : 0 < ‖b‖ := norm_pos_iff.2 hb
    have : 0 < (‖b‖ ^ 2) ^ 2 := by positivity
    linarith
  · exact h0

/-! ### Spectrum -/

theorem toMatrix_diag (e : OrthonormalBasis (Fin d) ℝ (Vec d)) (A : Mat d) (l : Fin d → ℝ)
    (h : ∀ j, app A (e j) = l j • e j) :
    LinearMap.toMatrix e.toBasis e.toBasis (Matrix.toEuclideanLin A) = Matrix.diagonal l := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  change ⟪e i, app A (e j)⟫ = _
  rw [h, real_inner_smul_right, e.inner_eq_ite, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

theorem det_diag (e : OrthonormalBasis (Fin d) ℝ (Vec d)) (A : Mat d) (l : Fin d → ℝ)
    (h : ∀ j, app A (e j) = l j • e j) : A.det = ∏ j, l j := by
  rw [← Matrix.det_diagonal, ← toMatrix_diag e A l h, LinearMap.det_toMatrix,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem rank_eq_range (A : Mat d) :
    A.rank = finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.rank_eq_finrank_range_toLin _ _ _

theorem rank_diag (e : OrthonormalBasis (Fin d) ℝ (Vec d)) (A : Mat d) (l : Fin d → ℝ)
    (h : ∀ j, app A (e j) = l j • e j) :
    A.rank = (univ.filter fun j => l j ≠ 0).card := by
  have : Matrix.toEuclideanLin A = Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal l) := by
    rw [← toMatrix_diag e A l h, Matrix.toLin_toMatrix]
  rw [rank_eq_range, this, ← Matrix.rank_eq_finrank_range_toLin, Matrix.rank_diagonal,
    Fintype.card_subtype]

structure Spec (c : Fin n → ℝ) (a : Fin n → Vec d) where
  e : OrthonormalBasis (Fin d) ℝ (Vec d)
  μ : Fin d → ℝ
  nonneg : ∀ j, 0 ≤ μ j
  eig : ∀ j, app (gram c a) (e j) = μ j • e j
  μ_eq : ∀ j, μ j = ∑ i, c i * ⟪a i, e j⟫ ^ 2
  inv : ∀ ρ : ℝ, 0 < ρ → ∀ b : Vec d,
    invQuad (shift (gram c a) ρ) b = ∑ j, ⟪b, e j⟫ ^ 2 / (μ j + ρ)
  tr : ∀ ρ : ℝ, 0 < ρ → ∑ i, c i * invQuad (shift (gram c a) ρ) (a i) =
    ∑ j, μ j / (μ j + ρ)

theorem nonempty_spec {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) :
    Nonempty (Spec c a) := by
  obtain ⟨e, μ, h1, h2, h3, h4, h5⟩ := exists_spectral hc a
  exact ⟨⟨e, μ, h1, h2, h3, h4, h5⟩⟩

theorem trace_outer_mul (c : ℝ) (b : Vec d) (B : Mat d) :
    (outer c b * B).trace = c * quad B b := by
  have : quad B b = ∑ i, ∑ j, b.ofLp i * (B i j * b.ofLp j) := by
    simp only [quad, app, PiLp.inner_apply, Matrix.toLpLin_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct, mul_sum, mul_comm]
  rw [this, sum_comm, mul_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem deff_pos (c : Fin n → ℝ) (a : Fin n → Vec d) {r : ℝ} (hr : 0 < r) :
    deff (gram c a) r = ∑ i, c i * invQuad (shift (gram c a) r) (a i) := by
  rw [deff, ite_eq_right hr.ne']
  conv_lhs => enter [1, 1]; rw [gram]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  exact sum_congr rfl fun i _ => trace_outer_mul _ _ _

theorem deff_zero (A : Mat d) : deff A 0 = A.rank := by simp [deff]

/-- Continuous extension of the spectral effective dimension to `r = 0`. -/
noncomputable def eff (μ : Fin d → ℝ) (r : ℝ) : ℝ :=
  ∑ j, if μ j = 0 then 0 else μ j / (μ j + r)

namespace Spec
variable {c : Fin n → ℝ} {a : Fin n → Vec d} (s : Spec c a)
include s

theorem rank_eq : (gram c a).rank = (univ.filter fun j => s.μ j ≠ 0).card :=
  rank_diag s.e _ s.μ s.eig

theorem eff_pos (r : ℝ) : eff s.μ r = ∑ j, s.μ j / (s.μ j + r) := by
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h <;> simp [h]

theorem eff_zero : eff s.μ 0 = (gram c a).rank := by
  rw [s.rank_eq, eff, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : s.μ j = 0 <;> simp [h]

theorem deff_eq {r : ℝ} (hr : 0 ≤ r) : deff (gram c a) r = eff s.μ r := by
  rcases hr.eq_or_lt with h | h
  · subst h; rw [deff_zero, s.eff_zero]
  · rw [deff_pos c a h, s.tr r h, s.eff_pos r]

theorem deff_eq_sum {r : ℝ} (hr : 0 < r) :
    deff (gram c a) r = ∑ j, s.μ j / (s.μ j + r) := by
  rw [deff_pos c a hr, s.tr r hr]

theorem det_shift (r : ℝ) : (shift (gram c a) r).det = ∏ j, (s.μ j + r) :=
  det_diag s.e _ _ fun j => by rw [app_shift, s.eig, add_smul]

theorem trace_inv (f : OrthonormalBasis (Fin d) ℝ (Vec d)) {r : ℝ} (hr : 0 < r) :
    ∑ l, invQuad (shift (gram c a) r) (f l) = ∑ j, 1 / (s.μ j + r) := by
  simp_rw [s.inv r hr]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_div, f.sum_sq_inner_right, s.e.norm_eq_one]; simp

theorem deff_eq_trace (f : OrthonormalBasis (Fin d) ℝ (Vec d)) {r : ℝ} (hr : 0 < r) :
    deff (gram c a) r = d - r * ∑ l, invQuad (shift (gram c a) r) (f l) := by
  rw [s.trace_inv f hr, s.deff_eq_sum hr, mul_sum]
  have : (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
  rw [this, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have : 0 < s.μ j + r := by linarith [s.nonneg j]
  field_simp; ring

theorem inner_eq_zero_of (hc : ∀ i, 0 ≤ c i) {j : Fin d} (hj : s.μ j = 0) {i : Fin n}
    (hi : 0 < c i) : ⟪a i, s.e j⟫ = 0 := by
  rw [s.μ_eq, sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hc i) (sq_nonneg _))] at hj
  have := hj i (mem_univ _)
  simpa [hi.ne'] using this

end Spec

/-! ### Kernel and range -/

theorem term_zero {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {x : Vec d}
    (h : quad (gram c a) x = 0) (i : Fin n) : c i * ⟪a i, x⟫ = 0 := by
  rw [quad_gram, sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hc i) (sq_nonneg _))] at h
  simpa using h i (mem_univ _)

theorem app_zero_of_quad {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {x : Vec d}
    (h : quad (gram c a) x = 0) : app (gram c a) x = 0 := by
  rw [app_gram]; exact sum_eq_zero fun i _ => by rw [term_zero hc h, zero_smul]

theorem quad_zero_of_app {A : Mat d} {x : Vec d} (h : app A x = 0) : quad A x = 0 := by
  simp [quad, h]

theorem rank_mono {c c' : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d)
    (h : ∀ x, quad (gram c a) x ≤ quad (gram c' a) x) :
    (gram c a).rank ≤ (gram c' a).rank := by
  rw [rank_eq_range, rank_eq_range]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (gram c a))
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (gram c' a))
  have h3 : LinearMap.ker (Matrix.toEuclideanLin (gram c' a)) ≤
      LinearMap.ker (Matrix.toEuclideanLin (gram c a)) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h4 := h x
    rw [quad_zero_of_app (A := gram c' a) hx] at h4
    exact app_zero_of_quad hc (le_antisymm h4 (quad_gram_nonneg hc a x))
  have := Submodule.finrank_mono h3
  omega

/-- `b` is orthogonal to the kernel of `gram c a`. -/
def InR (c : Fin n → ℝ) (a : Fin n → Vec d) (b : Vec d) : Prop :=
  ∀ z, (∀ i, 0 < c i → ⟪a i, z⟫ = 0) → ⟪b, z⟫ = 0

theorem app_zero_of_ker {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {z : Vec d}
    (h : ∀ i, 0 < c i → ⟪a i, z⟫ = 0) : app (gram c a) z = 0 := by
  rw [app_gram]
  refine sum_eq_zero fun i _ => ?_
  rcases (hc i).eq_or_lt with h0 | h0
  · simp [← h0]
  · simp [h i h0]

theorem inR_of_sol {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {b x : Vec d}
    (hx : app (gram c a) x = b) : InR c a b := by
  intro z hz
  rw [← hx, ← (psd_gram hc a).symm, app_zero_of_ker hc hz, inner_zero_right]

/-- Solution of `G x = b` lying in the range. -/
theorem exists_sol {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {b : Vec d}
    (hb : InR c a b) : ∃ x, InR c a x ∧ app (gram c a) x = b := by
  obtain ⟨s⟩ := nonempty_spec hc a
  refine ⟨∑ j, (⟪s.e j, b⟫ / s.μ j) • s.e j, ?_, ?_⟩
  · intro z hz
    rw [sum_inner]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : s.μ j = 0
    · simp [hj]
    · have : InR c a (s.e j) := inR_of_sol hc (x := (s.μ j)⁻¹ • s.e j) (by
        rw [app_vsmul, s.eig, smul_smul, inv_mul_cancel₀ hj, one_smul])
      rw [real_inner_smul_left, this z hz, mul_zero]
  · rw [app_vsum]
    conv_rhs => rw [← s.e.sum_repr' b]
    refine sum_congr rfl fun j _ => ?_
    rw [app_vsmul, s.eig, smul_smul]
    by_cases hj : s.μ j = 0
    · have : ⟪b, s.e j⟫ = 0 := hb _ fun i hi => s.inner_eq_zero_of hc hj hi
      rw [real_inner_comm] at this
      simp [hj, this]
    · rw [div_mul_cancel₀ _ hj]

theorem exists_ker {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {b : Vec d}
    (hb : ¬ InR c a b) : ∃ z, app (gram c a) z = 0 ∧ ⟪b, z⟫ = 1 := by
  simp only [InR, not_forall] at hb
  obtain ⟨z, hz, hne⟩ := hb
  refine ⟨(⟪b, z⟫)⁻¹ • z, ?_, ?_⟩
  · rw [app_vsmul, app_zero_of_ker hc hz, smul_zero]
  · rw [real_inner_smul_right, inv_mul_cancel₀ hne]

/-! ### Monotonicity of `deff` -/

theorem invQuad_anti {r r' : ℝ} {A B : Mat d} (hA : IsRidge r A) (hB : IsRidge r' B)
    (h : ∀ x, quad A x ≤ quad B x) (b : Vec d) : invQuad B b ≤ invQuad A b := by
  simpa using invQuad_le_mul hA hB one_pos (fun x => by simpa using h x) b

theorem deff_mono {c c' : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, 0 ≤ c' i)
    (a : Fin n → Vec d) (h : ∀ x, quad (gram c a) x ≤ quad (gram c' a) x) {r : ℝ}
    (hr : 0 ≤ r) : deff (gram c a) r ≤ deff (gram c' a) r := by
  rcases hr.eq_or_lt with h0 | h0
  · subst h0; rw [deff_zero, deff_zero]; exact_mod_cast rank_mono hc a h
  · obtain ⟨s⟩ := nonempty_spec hc a
    obtain ⟨s'⟩ := nonempty_spec hc' a
    rw [s.deff_eq_trace s.e h0, s'.deff_eq_trace s.e h0]
    have : ∑ l, invQuad (shift (gram c' a) r) (s.e l) ≤
        ∑ l, invQuad (shift (gram c a) r) (s.e l) :=
      sum_le_sum fun l _ => invQuad_anti (isRidge_gram hc a h0) (isRidge_gram hc' a h0)
        (fun x => by rw [quad_shift, quad_shift]; linarith [h x]) _
    nlinarith

/-! ### The adaptive ridge -/

theorem arho_nonneg (k : ℕ) (A : Mat d) : 0 ≤ adaptiveRho k A :=
  Real.sInf_nonneg fun _ h => h.1

theorem arho_le {k : ℕ} {A : Mat d} {r : ℝ} (hr : 0 ≤ r) (h : deff A r ≤ 3 * k) :
    adaptiveRho k A ≤ r :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr, h⟩

theorem eff_cont {μ : Fin d → ℝ} (hμ : ∀ j, 0 ≤ μ j) : ContinuousOn (eff μ) (Set.Ici 0) := by
  unfold eff
  refine continuousOn_finsetSum _ fun j _ => ?_
  by_cases hj : μ j = 0
  · simp only [hj, ite_true]; exact continuousOn_const
  · simp only [hj, ite_false]
    have hpos : 0 < μ j := lt_of_le_of_ne (hμ j) (Ne.symm hj)
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun r hr => ?_
    have : (0 : ℝ) ≤ r := hr
    exact (show 0 < μ j + r by linarith).ne'

theorem eff_anti {μ : Fin d → ℝ} (hμ : ∀ j, 0 ≤ μ j) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    eff μ t ≤ eff μ r := by
  refine sum_le_sum fun j _ => ?_
  split_ifs with hj
  · exact le_rfl
  · have hpos : 0 < μ j := lt_of_le_of_ne (hμ j) (Ne.symm hj)
    exact div_le_div_of_nonneg_left hpos.le (by linarith) (by linarith)

theorem eff_strictAnti {μ : Fin d → ℝ} (hμ : ∀ j, 0 ≤ μ j) (hne : ∃ j, μ j ≠ 0) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r < t) : eff μ t < eff μ r := by
  obtain ⟨j0, hj0⟩ := hne
  refine sum_lt_sum (fun j _ => ?_) ⟨j0, mem_univ _, ?_⟩
  · split_ifs with hj
    · exact le_rfl
    · have hpos : 0 < μ j := lt_of_le_of_ne (hμ j) (Ne.symm hj)
      exact div_le_div_of_nonneg_left hpos.le (by linarith) (by linarith)
  · simp only [hj0, ite_false]
    have hpos : 0 < μ j0 := lt_of_le_of_ne (hμ j0) (Ne.symm hj0)
    exact div_lt_div_of_pos_left hpos (by linarith) (by linarith)

theorem arho_zero {k : ℕ} {A : Mat d} (h : (A.rank : ℝ) ≤ 3 * k) : adaptiveRho k A = 0 :=
  le_antisymm (arho_le le_rfl (by rwa [deff_zero])) (arho_nonneg k A)

theorem arho_of_rank {k : ℕ} (hk : 1 ≤ k) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (a : Fin n → Vec d) (h : 3 * (k : ℝ) < (gram c a).rank) :
    0 < adaptiveRho k (gram c a) ∧
      deff (gram c a) (adaptiveRho k (gram c a)) = 3 * k := by
  obtain ⟨s⟩ := nonempty_spec hc a
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : ∃ j, s.μ j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : eff s.μ 0 = 0 := sum_eq_zero fun j _ => by simp [hcon j]
    rw [s.eff_zero] at this; linarith
  set T := ∑ j, s.μ j with hT
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => s.nonneg j
  have hR : (0 : ℝ) < T + 1 := by linarith
  have hsmall : eff s.μ (T + 1) ≤ 3 * k := by
    rw [s.eff_pos _]
    have : ∑ j, s.μ j / (s.μ j + (T + 1)) ≤ ∑ j, s.μ j / (T + 1) :=
      sum_le_sum fun j _ => div_le_div_of_nonneg_left (s.nonneg j) hR (by linarith [s.nonneg j])
    rw [← Finset.sum_div, ← hT] at this
    have : T / (T + 1) ≤ 1 := (div_le_one hR).2 (by linarith)
    linarith
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc' hR.le
    ((eff_cont s.nonneg).mono Set.Icc_subset_Ici_self)
    (show 3 * (k : ℝ) ∈ Set.Icc (eff s.μ (T + 1)) (eff s.μ 0) from
      ⟨hsmall, by rw [s.eff_zero]; exact h.le⟩)
  have hr0 : 0 < r := by
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0, s.eff_zero] at hreq; linarith
    · exact h0
  have hmem : deff (gram c a) r = 3 * k := by rw [s.deff_eq hr.1, hreq]
  have heq : adaptiveRho k (gram c a) = r := by
    refine le_antisymm (arho_le hr.1 hmem.le) (le_csInf ⟨r, hr.1, hmem.le⟩ ?_)
    rintro t ⟨ht, htd⟩
    by_contra hlt
    push Not at hlt
    have := eff_strictAnti s.nonneg hne ht hlt
    rw [s.deff_eq ht] at htd
    linarith
  rw [heq]; exact ⟨hr0, hmem⟩

theorem deff_arho_le {k : ℕ} (hk : 1 ≤ k) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (a : Fin n → Vec d) : deff (gram c a) (adaptiveRho k (gram c a)) ≤ 3 * k := by
  rcases le_or_gt ((gram c a).rank : ℝ) (3 * k) with h | h
  · rw [arho_zero h, deff_zero]; exact h
  · exact (arho_of_rank hk hc a h).2.le

theorem deff_arho_eq {k : ℕ} (hk : 1 ≤ k) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (a : Fin n → Vec d) (h0 : 0 < adaptiveRho k (gram c a)) :
    deff (gram c a) (adaptiveRho k (gram c a)) = 3 * k ∧
      3 * (k : ℝ) < (gram c a).rank := by
  rcases le_or_gt ((gram c a).rank : ℝ) (3 * k) with h | h
  · rw [arho_zero h] at h0; exact absurd h0 (lt_irrefl _)
  · exact ⟨(arho_of_rank hk hc a h).2, h⟩

theorem rank_le_of_arho {k : ℕ} (hk : 1 ≤ k) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (a : Fin n → Vec d) (h0 : adaptiveRho k (gram c a) = 0) :
    ((gram c a).rank : ℝ) ≤ 3 * k := by
  have := deff_arho_le hk hc a
  rwa [h0, deff_zero] at this

theorem arho_mono {k : ℕ} (hk : 1 ≤ k) {c c' : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hc' : ∀ i, 0 ≤ c' i) (a : Fin n → Vec d)
    (h : ∀ x, quad (gram c a) x ≤ quad (gram c' a) x) :
    adaptiveRho k (gram c a) ≤ adaptiveRho k (gram c' a) :=
  arho_le (arho_nonneg _ _)
    ((deff_mono hc hc' a h (arho_nonneg _ _)).trans (deff_arho_le hk hc' a))

/-! ### Scalar facts -/

theorem coef_eq {p t : ℝ} (ht : 0 < t) : t ^ theta p = t / t ^ (2 / p) := by
  rw [theta, rpow_sub ht, rpow_one]

theorem coef_mul {p t : ℝ} (ht : 0 < t) : t ^ theta p * t ^ (2 / p) = t := by
  rw [coef_eq ht, div_mul_cancel₀ _ (rpow_pos_of_pos ht _).ne']

theorem rpow_back {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) : (t ^ (2 / p)) ^ (p / 2) = t := by
  rw [← rpow_mul ht, show 2 / p * (p / 2) = 1 by field_simp, rpow_one]

theorem rpow_back' {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) : (t ^ (p / 2)) ^ (2 / p) = t := by
  rw [← rpow_mul ht, show p / 2 * (2 / p) = 1 by field_simp, rpow_one]

theorem fix_iff {p t Q : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (hQ : 0 ≤ Q) :
    t = Q ^ (p / 2) ↔ t ^ (2 / p) = Q := by
  constructor
  · rintro rfl; exact rpow_back' hp hQ
  · rintro rfl; exact (rpow_back hp ht).symm

theorem scalar_iff {p t Q : ℝ} (hp : 0 < p) (ht : 0 < t) (hQ : 0 < Q) :
    t = (Q / (1 + t ^ theta p * Q)) ^ (p / 2) ↔ t ^ (2 / p) = (1 - t) * Q := by
  have hc : 0 < t ^ theta p := rpow_pos_of_pos ht _
  have hden : 0 < 1 + t ^ theta p * Q := by positivity
  rw [fix_iff hp ht.le (by positivity), eq_div_iff hden.ne']
  have : t ^ (2 / p) * (1 + t ^ theta p * Q) = t ^ (2 / p) + t * Q := by
    have := coef_mul (p := p) ht
    linear_combination Q * this
  rw [this]; constructor <;> intro h <;> linarith

theorem scalar_exists {p Q : ℝ} (hp : 0 < p) (hQ : 0 < Q) :
    ∃ t, 0 < t ∧ t ^ (2 / p) = (1 - t) * Q := by
  have hs : 0 < 2 / p := by positivity
  have hcont : Continuous fun t : ℝ => t ^ (2 / p) - (1 - t) * Q :=
    (Real.continuous_rpow_const hs.le).sub (by fun_prop)
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ (2 / p) - (1 - 0) * Q) ((1 : ℝ) ^ (2 / p) - (1 - 1) * Q)
      from by simp [zero_rpow hs.ne', hQ.le])
  simp only at hteq
  refine ⟨t, ?_, by linarith⟩
  rcases ht.1.eq_or_lt with h | h
  · subst h; rw [zero_rpow hs.ne'] at hteq; linarith
  · exact h

theorem scalar_lt_one {p t Q : ℝ} (ht : 0 < t) (hQ : 0 < Q)
    (h : t ^ (2 / p) = (1 - t) * Q) : t < 1 := by
  have := rpow_pos_of_pos ht (2 / p)
  rw [h] at this
  have := pos_of_mul_pos_left this hQ.le
  linarith

theorem scalar_unique {p t t' Q : ℝ} (hp : 0 < p) (ht : 0 < t) (ht' : 0 < t') (hQ : 0 < Q)
    (h : t ^ (2 / p) = (1 - t) * Q) (h' : t' ^ (2 / p) = (1 - t') * Q) : t = t' := by
  have hs : 0 < 2 / p := by positivity
  rcases lt_trichotomy t t' with hl | hl | hl
  · have := rpow_lt_rpow ht.le hl hs; nlinarith
  · exact hl
  · have := rpow_lt_rpow ht'.le hl hs; nlinarith

/-! ### One step -/

/-- The matrix `G + t • b bᵀ + r I`. -/
def upd (c : Fin n → ℝ) (a : Fin n → Vec d) (t : ℝ) (b : Vec d) (r : ℝ) : Mat d :=
  shift (gram c a + outer t b) r

theorem psd_upd {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {t r : ℝ}
    (ht : 0 ≤ t) (b : Vec d) (hr : 0 ≤ r) : PSD (upd c a t b r) :=
  ((psd_gram hc a).add (psd_outer ht b)).shift hr

theorem app_upd (c : Fin n → ℝ) (a : Fin n → Vec d) (t : ℝ) (b : Vec d) (r : ℝ) (x : Vec d) :
    app (upd c a t b r) x = app (shift (gram c a) r) x + (t * ⟪b, x⟫) • b := by
  simp only [upd, app_shift, app_add, app_outer]; abel

theorem sol_in {c : Fin n → ℝ} {a : Fin n → Vec d} {t r : ℝ} {b x : Vec d}
    (hx : app (shift (gram c a) r) x = b) (hden : 1 + t * ⟪b, x⟫ ≠ 0) :
    app (upd c a t b r) ((1 + t * ⟪b, x⟫)⁻¹ • x) = b := by
  rw [app_upd, app_vsmul, hx, real_inner_smul_right, ← add_smul]
  conv_rhs => rw [← one_smul ℝ b]
  congr 1
  field_simp

theorem pinv_in {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {t r : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r) {b x : Vec d} (hb : b ≠ 0)
    (hx : app (shift (gram c a) r) x = b) :
    pinvQuad (upd c a t b r) b = ⟪b, x⟫ / (1 + t * ⟪b, x⟫) := by
  have hQ := inner_sol_pos ((psd_gram hc a).shift hr) hb hx
  rw [(psd_upd hc a ht b hr).pinv_eq (sol_in hx (by positivity)), real_inner_smul_right]
  ring

theorem sol_out {c : Fin n → ℝ} {a : Fin n → Vec d} {t : ℝ} (ht : 0 < t) {b z : Vec d}
    (hz : app (gram c a) z = 0) (hbz : ⟪b, z⟫ = 1) :
    app (upd c a t b 0) (t⁻¹ • z) = b := by
  rw [app_upd, shift_zero, app_vsmul, hz, smul_zero, zero_add, real_inner_smul_right, hbz,
    mul_one, mul_inv_cancel₀ ht.ne', one_smul]

theorem pinv_out {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {a : Fin n → Vec d} {t : ℝ}
    (ht : 0 < t) {b z : Vec d} (hz : app (gram c a) z = 0) (hbz : ⟪b, z⟫ = 1) :
    pinvQuad (upd c a t b 0) b = t⁻¹ := by
  rw [(psd_upd hc a ht.le b le_rfl).pinv_eq (sol_out ht hz hbz), real_inner_smul_right, hbz,
    mul_one]

/-- Dichotomy for the base matrix. -/
theorem dichotomy {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {r : ℝ}
    (hr : 0 ≤ r) (b : Vec d) :
    (∃ x, app (shift (gram c a) r) x = b) ∨
      (r = 0 ∧ ¬ InR c a b ∧ ∃ z, app (gram c a) z = 0 ∧ ⟪b, z⟫ = 1) := by
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    by_cases hb : InR c a b
    · obtain ⟨x, _, hx⟩ := exists_sol hc hb
      exact Or.inl ⟨x, by rwa [shift_zero]⟩
    · exact Or.inr ⟨rfl, hb, exists_ker hc hb⟩
  · exact Or.inl ⟨_, (isRidge_gram hc a h0).app_inv b⟩

theorem exists_sol_upd {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {t r : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) {b : Vec d} (hb : b ≠ 0) : ∃ x, app (upd c a t b r) x = b := by
  rcases dichotomy hc a hr b with ⟨x, hx⟩ | ⟨rfl, _, z, hz, hbz⟩
  · have hQ := inner_sol_pos ((psd_gram hc a).shift hr) hb hx
    exact ⟨_, sol_in hx (by positivity)⟩
  · exact ⟨_, sol_out ht hz hbz⟩

def IsStep (p : ℝ) (c : Fin n → ℝ) (a : Fin n → Vec d) (r : ℝ) (b : Vec d) (t : ℝ) : Prop :=
  0 < t ∧ t = pinvQuad (upd c a (t ^ theta p) b r) b ^ (p / 2)

theorem out_iff {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    t = (t ^ theta p)⁻¹ ^ (p / 2) ↔ t = 1 := by
  have hc : 0 < t ^ theta p := rpow_pos_of_pos ht _
  rw [fix_iff hp ht.le (by positivity), coef_eq ht, inv_div,
    eq_div_iff ht.ne']
  have := rpow_pos_of_pos ht (2 / p)
  constructor
  · intro h; nlinarith
  · rintro rfl; ring

theorem step_unique_exists {p : ℝ} (hp : 0 < p) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (a : Fin n → Vec d) {r : ℝ} (hr : 0 ≤ r) {b : Vec d} (hb : b ≠ 0) :
    ∃! t, IsStep p c a r b t := by
  rcases dichotomy hc a hr b with ⟨x, hx⟩ | ⟨rfl, _, z, hz, hbz⟩
  · have hQ := inner_sol_pos ((psd_gram hc a).shift hr) hb hx
    have key : ∀ t, 0 < t → (IsStep p c a r b t ↔ t ^ (2 / p) = (1 - t) * ⟪b, x⟫) := by
      intro t ht
      rw [IsStep, pinv_in hc (rpow_nonneg ht.le _) hr hb hx, scalar_iff hp ht hQ]
      simp [ht]
    obtain ⟨t, ht, hteq⟩ := scalar_exists hp hQ
    refine ⟨t, (key t ht).2 hteq, fun t' h' => ?_⟩
    exact scalar_unique hp h'.1 ht hQ ((key t' h'.1).1 h') hteq
  · have key : ∀ t, 0 < t → (IsStep p c a 0 b t ↔ t = 1) := by
      intro t ht
      rw [IsStep, pinv_out hc (rpow_pos_of_pos ht _) hz hbz, out_iff hp ht]
      simp [ht]
    exact ⟨1, (key 1 one_pos).2 rfl, fun t' h' => (key t' h'.1).1 h'⟩

theorem IsStep.score {p : ℝ} (hp : 0 < p) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a : Fin n → Vec d} {r : ℝ} (hr : 0 ≤ r) {b : Vec d} (hb : b ≠ 0) {t : ℝ}
    (h : IsStep p c a r b t) : pinvQuad (upd c a (t ^ theta p) b r) b = t ^ (2 / p) := by
  obtain ⟨x, hx⟩ := exists_sol_upd hc a (rpow_pos_of_pos h.1 (theta p)) hr hb
  have hP := psd_upd hc a (rpow_nonneg h.1.le (theta p)) b hr
  have := inner_sol_pos hP hb hx
  rw [← hP.pinv_eq hx] at this
  exact ((fix_iff hp h.1.le this.le).1 h.2).symm

theorem IsStep.scalar {p : ℝ} (hp : 0 < p) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a : Fin n → Vec d} {r : ℝ} (hr : 0 ≤ r) {b x : Vec d} (hb : b ≠ 0) {t : ℝ}
    (h : IsStep p c a r b t) (hx : app (shift (gram c a) r) x = b) :
    t < 1 ∧ t ^ (2 / p) = (1 - t) * ⟪b, x⟫ := by
  have hQ := inner_sol_pos ((psd_gram hc a).shift hr) hb hx
  have h2 := h.2
  rw [pinv_in hc (rpow_nonneg h.1.le _) hr hb hx, scalar_iff hp h.1 hQ] at h2
  exact ⟨scalar_lt_one h.1 hQ h2, h2⟩

theorem IsStep.out {p : ℝ} (hp : 0 < p) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a : Fin n → Vec d} {b : Vec d} {t : ℝ} (h : IsStep p c a 0 b t) (hb : ¬ InR c a b) :
    t = 1 := by
  obtain ⟨z, hz, hbz⟩ := exists_ker hc hb
  have h2 := h.2
  rwa [pinv_out hc (rpow_pos_of_pos h.1 _) hz hbz, out_iff hp h.1] at h2

theorem IsStep.le_one {p : ℝ} (hp : 0 < p) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a : Fin n → Vec d} {r : ℝ} (hr : 0 ≤ r) {b : Vec d} (hb : b ≠ 0) {t : ℝ}
    (h : IsStep p c a r b t) : t ≤ 1 := by
  rcases dichotomy hc a hr b with ⟨x, hx⟩ | ⟨rfl, hn, _⟩
  · exact (h.scalar hp hc hr hb hx).1.le
  · exact (h.out hp hc hn).le

/-! ### Prefixes -/

noncomputable def coef (p : ℝ) (w : Fin n → ℝ) : Fin n → ℝ := fun i => w i ^ theta p

def pre (c : Fin n → ℝ) (m : ℕ) : Fin n → ℝ := fun j => if j.val < m then c j else 0

theorem pre_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (m : ℕ) : ∀ i, 0 ≤ pre c m i := by
  intro i; unfold pre; split_ifs
  · exact hc i
  · exact le_rfl

theorem coef_nonneg (p : ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) : ∀ i, 0 ≤ coef p w i :=
  fun i => rpow_nonneg (hw i).le _

theorem gramBefore_eq (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) :
    gramBefore p a w i = gram (pre (coef p w) i) a := rfl

theorem pre_full (c : Fin n → ℝ) : pre c n = c := by
  funext j; simp [pre]

theorem pre_mono {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) {m m' : ℕ} (h : m ≤ m') :
    ∀ i, pre c m i ≤ pre c m' i := by
  intro i; unfold pre
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · exact hc i
  · exact le_rfl

theorem gram_pre_succ (c : Fin n → ℝ) (a : Fin n → Vec d) (i : Fin n) :
    gram (pre c (i.val + 1)) a = gram (pre c i) a + outer (c i) (a i) := by
  have : ∀ j, outer (pre c (i.val + 1) j) (a j) =
      outer (pre c i j) (a j) + if j = i then outer (c i) (a i) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [pre, outer]
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have : (j.val < i.val + 1) ↔ j.val < i.val := by omega
      simp [pre, hj, this]
  simp only [gram, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

end RidgeLewis.AdaptAux
