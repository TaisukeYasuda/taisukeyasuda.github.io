import RidgeLewis.Defs

/-! # Shared linear algebra and inequalities -/

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ}

namespace MassAux

theorem inner_eq_dot (x y : Vec d) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem ofLp_app (A : Mat d) (x : Vec d) : (app A x).ofLp = A.mulVec x.ofLp := rfl

theorem app_add (A B : Mat d) (x : Vec d) : app (A + B) x = app A x + app B x := by
  simp [app]

theorem app_smul (c : ℝ) (A : Mat d) (x : Vec d) : app (c • A) x = c • app A x := by
  simp [app]

theorem app_one (x : Vec d) : app (1 : Mat d) x = x := by
  simp [app]

theorem app_mul (A B : Mat d) (x : Vec d) : app (A * B) x = app A (app B x) := by
  simp [app]

theorem app_add_right (A : Mat d) (x y : Vec d) : app A (x + y) = app A x + app A y :=
  map_add _ _ _

theorem app_sub_right (A : Mat d) (x y : Vec d) : app A (x - y) = app A x - app A y :=
  map_sub _ _ _

theorem app_smul_right (A : Mat d) (c : ℝ) (x : Vec d) : app A (c • x) = c • app A x :=
  map_smul _ _ _

theorem app_sum_right {ι : Type*} (A : Mat d) (s : Finset ι) (f : ι → Vec d) :
    app A (∑ i ∈ s, f i) = ∑ i ∈ s, app A (f i) :=
  map_sum _ _ _

theorem quad_smul_right (A : Mat d) (c : ℝ) (x : Vec d) : quad A (c • x) = c ^ 2 * quad A x := by
  rw [quad, quad, app_smul_right, real_inner_smul_left, real_inner_smul_right]
  ring

theorem isSymm_outer (c : ℝ) (a : Vec d) : (outer c a).IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp [outer, Matrix.vecMulVec_apply, mul_comm]

theorem isSymm_gram (c : Fin n → ℝ) (a : Fin n → Vec d) : (gram c a).IsSymm := by
  unfold Matrix.IsSymm gram
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ => (isSymm_outer (c i) (a i)).eq

theorem isSymmetric_of_isSymm {A : Mat d} (h : A.IsSymm) :
    (Matrix.toEuclideanLin A).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr h)

end MassAux

open MassAux

/-! ### Quadratic forms -/

theorem app_outer (c : ℝ) (a x : Vec d) : app (outer c a) x = (c * ⟪a, x⟫) • a := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_app, outer, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, inner_eq_dot]
  funext i
  simp [mul_assoc]

theorem app_gram (c : Fin n → ℝ) (a : Fin n → Vec d) (x : Vec d) :
    app (gram c a) x = ∑ i, (c i * ⟪a i, x⟫) • a i := by
  simp only [← app_outer]
  simp [app, gram]

theorem quad_gram (c : Fin n → ℝ) (a : Fin n → Vec d) (x : Vec d) :
    quad (gram c a) x = ∑ i, c i * ⟪a i, x⟫ ^ 2 := by
  rw [quad, app_gram, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm (a i) x]
  ring

theorem quad_outer (c : ℝ) (a x : Vec d) : quad (outer c a) x = c * ⟪a, x⟫ ^ 2 := by
  rw [quad, app_outer, real_inner_smul_right, real_inner_comm a x]
  ring

theorem quad_add (A B : Mat d) (x : Vec d) : quad (A + B) x = quad A x + quad B x := by
  rw [quad, quad, quad, app_add, inner_add_right]

theorem quad_shift (G : Mat d) (ρ : ℝ) (x : Vec d) :
    quad (shift G ρ) x = quad G x + ρ * ‖x‖ ^ 2 := by
  rw [shift, quad_add, quad, quad, app_smul, app_one, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

theorem app_shift (G : Mat d) (ρ : ℝ) (x : Vec d) : app (shift G ρ) x = app G x + ρ • x := by
  rw [shift, app_add, app_smul, app_one]

theorem quad_smul (c : ℝ) (A : Mat d) (x : Vec d) : quad (c • A) x = c * quad A x := by
  rw [quad, quad, app_smul, real_inner_smul_right]

theorem quad_M (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (x : Vec d) :
    quad (M p lam a w) x = (∑ i, w i ^ theta p * ⟪a i, x⟫ ^ 2) + rho p lam * ‖x‖ ^ 2 := by
  rw [M, G, quad_shift, quad_gram]

/-- Symmetric matrices bounded below by `ρ I`. -/
structure IsRidge (ρ : ℝ) (A : Mat d) : Prop where
  rho_pos : 0 < ρ
  symm : A.IsSymm
  lower : ∀ x, ρ * ‖x‖ ^ 2 ≤ quad A x

theorem isRidge_gram {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {ρ : ℝ}
    (hρ : 0 < ρ) : IsRidge ρ (shift (gram c a) ρ) := by
  refine ⟨hρ, ?_, fun x => ?_⟩
  · refine (isSymm_gram c a).add (Matrix.IsSymm.ext fun i j => ?_)
    simp [Matrix.one_apply, eq_comm]
  · rw [quad_shift, quad_gram]
    have : 0 ≤ ∑ i, c i * ⟪a i, x⟫ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
    linarith

theorem rho_pos {p lam : ℝ} (h : 0 < lam) : 0 < rho p lam := by
  exact Real.rpow_pos_of_pos h _

theorem isRidge_M {p lam : ℝ} (h : 0 < lam) (a : Fin n → Vec d) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) : IsRidge (rho p lam) (M p lam a w) := by
  exact isRidge_gram (fun i => Real.rpow_nonneg (hw i) _) a (rho_pos h)

namespace MassAux

theorem quad_nonneg {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (x : Vec d) : 0 ≤ quad A x :=
  le_trans (mul_nonneg hA.rho_pos.le (sq_nonneg _)) (hA.lower x)

theorem quad_pos {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) {x : Vec d} (hx : x ≠ 0) :
    0 < quad A x :=
  lt_of_lt_of_le (mul_pos hA.rho_pos (pow_pos (norm_pos_iff.mpr hx) 2)) (hA.lower x)

theorem mul_quad_le_of_inner_eq {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (g x : Vec d)
    (h : ⟪g, x⟫ = quad A x) : ρ * quad A x ≤ ‖g‖ ^ 2 := by
  have h1 := sq_nonneg ‖g - ρ • x‖
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm g x, h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have h2 := mul_le_mul_of_nonneg_left (hA.lower x) hA.rho_pos.le
  linarith

end MassAux

theorem IsRidge.det_pos {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) : 0 < A.det := by
  have hP : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hA.symm) fun x hx => ?_
    have hx' : (WithLp.toLp 2 x : Vec d) ≠ 0 := by
      intro h0
      exact hx (congrArg WithLp.ofLp h0)
    have := quad_pos hA hx'
    rw [quad, inner_eq_dot, ofLp_app] at this
    rw [star_trivial]
    exact this
  exact hP.det_pos

theorem IsRidge.inner_symm {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (x y : Vec d) :
    ⟪x, app A y⟫ = ⟪app A x, y⟫ := by
  exact (isSymmetric_of_isSymm hA.symm x y).symm

theorem IsRidge.app_inv {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (x : Vec d) :
    app A (app A⁻¹ x) = x := by
  rw [← app_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), app_one]

theorem IsRidge.inv_app {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (x : Vec d) :
    app A⁻¹ (app A x) = x := by
  rw [← app_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), app_one]

/-- `aᵀ A⁻¹ a = (A⁻¹ a)ᵀ A (A⁻¹ a)`. -/
theorem IsRidge.invQuad_eq {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a : Vec d) :
    invQuad A a = quad A (app A⁻¹ a) := by
  rw [quad, hA.app_inv, real_inner_comm]
  rfl

namespace MassAux

/-- `⟨a, x⟩ = ⟨A⁻¹ a, A x⟩`. -/
theorem inner_inv_app {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a x : Vec d) :
    ⟪app A⁻¹ a, app A x⟫ = ⟪a, x⟫ := by
  rw [hA.inner_symm, hA.app_inv]

theorem inner_inv_symm {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (x y : Vec d) :
    ⟪x, app A⁻¹ y⟫ = ⟪app A⁻¹ x, y⟫ := by
  conv_lhs => rw [← hA.app_inv x]
  rw [← hA.inner_symm, hA.app_inv]

theorem quad_sub_right {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (x y : Vec d) :
    quad A (x - y) = quad A x - 2 * ⟪x, app A y⟫ + quad A y := by
  have : ⟪y, app A x⟫ = ⟪x, app A y⟫ := by rw [hA.inner_symm, real_inner_comm]
  rw [quad, quad, quad, app_sub_right, inner_sub_left, inner_sub_right, inner_sub_right, this]
  ring

theorem invQuad_eq_inner {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a : Vec d) :
    invQuad A a = ⟪a, app A⁻¹ a⟫ := by
  rw [hA.invQuad_eq, quad, hA.app_inv, real_inner_comm]

end MassAux

/-- Variational characterization of `aᵀ A⁻¹ a`. -/
theorem IsRidge.le_invQuad {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a x : Vec d) :
    2 * ⟪a, x⟫ - quad A x ≤ invQuad A a := by
  have h := quad_nonneg hA (app A⁻¹ a - x)
  rw [quad_sub_right hA, inner_inv_app hA, ← hA.invQuad_eq] at h
  linarith

theorem IsRidge.sq_inner_le {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a x : Vec d) :
    ⟪a, x⟫ ^ 2 ≤ invQuad A a * quad A x := by
  by_cases hx : x = 0
  · subst hx
    simp [quad, app]
  have hQ := quad_pos hA hx
  have h := hA.le_invQuad a ((⟪a, x⟫ / quad A x) • x)
  rw [real_inner_smul_right, quad_smul_right] at h
  have h2 : 2 * (⟪a, x⟫ / quad A x * ⟪a, x⟫) - (⟪a, x⟫ / quad A x) ^ 2 * quad A x =
      ⟪a, x⟫ ^ 2 / quad A x := by
    field_simp
    ring
  rw [h2, div_le_iff₀ hQ] at h
  exact h

theorem IsRidge.invQuad_nonneg {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a : Vec d) :
    0 ≤ invQuad A a := by
  rw [hA.invQuad_eq]
  exact quad_nonneg hA _

theorem IsRidge.invQuad_pos {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) {a : Vec d} (ha : a ≠ 0) :
    0 < invQuad A a := by
  rw [hA.invQuad_eq]
  refine quad_pos hA fun h0 => ha ?_
  rw [← hA.app_inv a, h0]
  simp [app]

theorem IsRidge.invQuad_le {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a : Vec d) :
    ρ * invQuad A a ≤ ‖a‖ ^ 2 := by
  rw [hA.invQuad_eq]
  refine mul_quad_le_of_inner_eq hA a _ ?_
  rw [← hA.invQuad_eq, invQuad_eq_inner hA]

theorem IsRidge.norm_inv_le {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (a : Vec d) :
    ρ * ‖app A⁻¹ a‖ ^ 2 ≤ invQuad A a := by
  rw [hA.invQuad_eq]
  exact hA.lower _

/-- If `A ≼ c B` then `bᵀ B⁻¹ b ≤ c bᵀ A⁻¹ b`. -/
theorem invQuad_le_mul {ρ ρ' c : ℝ} {A B : Mat d} (hA : IsRidge ρ A) (hB : IsRidge ρ' B)
    (hc : 0 < c) (h : ∀ x, quad A x ≤ c * quad B x) (b : Vec d) :
    invQuad B b ≤ c * invQuad A b := by
  have h1 := hA.le_invQuad b (c⁻¹ • app B⁻¹ b)
  rw [real_inner_smul_right, quad_smul_right, ← invQuad_eq_inner hB] at h1
  have h2 := h (app B⁻¹ b)
  rw [← hB.invQuad_eq] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg c⁻¹)
  have h4 : 2 * (c⁻¹ * invQuad B b) - c⁻¹ ^ 2 * (c * invQuad B b) = invQuad B b / c := by
    field_simp
    ring
  have h5 : invQuad B b / c ≤ invQuad A b := by linarith
  rw [div_le_iff₀ hc] at h5
  linarith

/-! ### The split (4) -/

namespace MassAux

/-- The compression of `A⁻¹` to `F`. -/
noncomputable def compress (A : Mat d) (F : Subspace d) : F →ₗ[ℝ] F :=
  (F.orthogonalProjectionOnto : Vec d →ₗ[ℝ] F) ∘ₗ Matrix.toEuclideanLin A⁻¹ ∘ₗ F.subtype

theorem compress_apply (A : Mat d) (F : Subspace d) (u : F) :
    compress A F u = F.orthogonalProjectionOnto (app A⁻¹ u) := rfl

theorem inner_compress_left (A : Mat d) (F : Subspace d) (u v : F) :
    ⟪compress A F u, v⟫ = ⟪app A⁻¹ u, (v : Vec d)⟫ := by
  rw [compress_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem inner_compress_right (A : Mat d) (F : Subspace d) (u v : F) :
    ⟪u, compress A F v⟫ = ⟪(u : Vec d), app A⁻¹ v⟫ := by
  rw [compress_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem compress_isSymmetric {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (F : Subspace d) :
    (compress A F).IsSymmetric := by
  intro u v
  rw [inner_compress_left, inner_compress_right, inner_inv_symm hA]

/-- An `A`-orthonormal basis of `A⁻¹ F`. -/
theorem exists_frame {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (F : Subspace d) :
    ∃ e : Fin (finrank ℝ F) → Vec d,
      (∀ j l, ⟪e j, app A (e l)⟫ = if j = l then 1 else 0) ∧
      (∀ j, app A (e j) ∈ F) ∧
      (∀ x, (∀ j, ⟪app A (e j), x⟫ = 0) → ∀ f ∈ F, ⟪f, x⟫ = 0) := by
  have hT := compress_isSymmetric hA F
  set v := hT.eigenvectorBasis (n := finrank ℝ F) rfl
  set μ := hT.eigenvalues (n := finrank ℝ F) rfl
  have hv : ∀ j l, ⟪app A⁻¹ (v j), (v l : Vec d)⟫ = μ j * (if j = l then 1 else 0) := by
    intro j l
    rw [← inner_compress_left, hT.apply_eigenvectorBasis, real_inner_smul_left,
      v.inner_eq_ite]
    rfl
  have hμ : ∀ j, 0 < μ j := by
    intro j
    have h := hv j j
    simp only [↓reduceIte, mul_one] at h
    rw [← h, real_inner_comm, ← invQuad_eq_inner hA]
    refine hA.invQuad_pos ?_
    have := v.orthonormal.ne_zero j
    exact fun h0 => this (Subtype.ext h0)
  have hs : ∀ j, 0 < √(μ j) := fun j => Real.sqrt_pos.mpr (hμ j)
  refine ⟨fun j => (√(μ j))⁻¹ • app A⁻¹ (v j), fun j l => ?_, fun j => ?_, fun x hx f hf => ?_⟩
  · simp only [app_smul_right, hA.app_inv, real_inner_smul_left, real_inner_smul_right, hv]
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte, mul_one]
      have h1 := Real.mul_self_sqrt (hμ j).le
      have h2 := (hs j).ne'
      field_simp
      linarith
    · simp [hjl]
  · simp only [app_smul_right, hA.app_inv]
    exact F.smul_mem _ (v j).2
  · have hx' : ∀ j, ⟪(v j : Vec d), x⟫ = 0 := by
      intro j
      have := hx j
      simp only [app_smul_right, hA.app_inv, real_inner_smul_left, mul_eq_zero] at this
      exact this.resolve_left (inv_ne_zero (hs j).ne')
    have hsum : f = ∑ j, ⟪v j, (⟨f, hf⟩ : F)⟫ • (v j : Vec d) := by
      have := congrArg Subtype.val (v.sum_repr' ⟨f, hf⟩)
      simpa using this.symm
    rw [hsum, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left, hx', mul_zero]

end MassAux

/-- (4) for an arbitrary family. `qin i + qout i = a iᵀ A⁻¹ a i`, where `qin` is the part
along `A^{-1/2} F`. The vectors `e j` are an `A`-orthonormal basis of `A⁻¹ F`. -/
theorem exists_split {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (F : Subspace d) :
    ∃ e : Fin (finrank ℝ F) → Vec d,
      (∀ j l, ⟪e j, app A (e l)⟫ = if j = l then 1 else 0) ∧
      ∀ b : Vec d, (∑ j, ⟪b, e j⟫ ^ 2) ≤ invQuad A b ∧
        ρ * (invQuad A b - ∑ j, ⟪b, e j⟫ ^ 2) ≤ ‖resid F b‖ ^ 2 := by
  obtain ⟨e, he, hmem, hspan⟩ := exists_frame hA F
  refine ⟨e, he, fun b => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : Vec d, y = ∑ j, ⟪b, e j⟫ • e j := ⟨_, rfl⟩
  have hey : ∀ l, ⟪e l, app A y⟫ = ⟪b, e l⟫ := by
    intro l
    rw [hy, app_sum_right, inner_sum]
    simp only [app_smul_right, real_inner_smul_right, he, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hby : ⟪b, y⟫ = ∑ j, ⟪b, e j⟫ ^ 2 := by
    rw [hy, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, sq]
  have hyy : quad A y = ∑ j, ⟪b, e j⟫ ^ 2 := by
    have : ⟪y, app A y⟫ = ⟪∑ j, ⟪b, e j⟫ • e j, app A y⟫ := by rw [← hy]
    rw [quad, this, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, hey, sq]
  have hAy : app A y ∈ F := by
    rw [hy, app_sum_right]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [app_smul_right]
    exact F.smul_mem _ (hmem j)
  obtain ⟨x, hx⟩ : ∃ x : Vec d, x = app A⁻¹ b - y := ⟨_, rfl⟩
  have hqx : quad A x = invQuad A b - ∑ j, ⟪b, e j⟫ ^ 2 := by
    rw [hx, quad_sub_right hA, inner_inv_app hA, ← hA.invQuad_eq, hby, hyy]
    ring
  have horth : ∀ f ∈ F, ⟪f, x⟫ = 0 := by
    refine hspan x fun j => ?_
    rw [← hA.inner_symm, hx, app_sub_right, hA.app_inv, inner_sub_right, hey,
      real_inner_comm, sub_self]
  have hbx : ⟪b, x⟫ = quad A x := by
    have hAx : app A x = b - app A y := by rw [hx, app_sub_right, hA.app_inv]
    rw [quad, hAx, inner_sub_right, real_inner_comm x b,
      real_inner_comm (app A y) x, horth _ hAy, sub_zero]
  have hrx : ⟪resid F b, x⟫ = quad A x := by
    rw [resid, inner_sub_left, horth _ (F.starProjection_apply_mem b), sub_zero, hbx]
  rw [← hqx]
  exact ⟨sub_nonneg.mp (hqx ▸ quad_nonneg hA x), mul_quad_le_of_inner_eq hA _ x hrx⟩

/-! ### Rank-one updates -/

theorem sherman_morrison {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) {c : ℝ} (hc : 0 ≤ c)
    (a : Vec d) : invQuad (A + outer c a) a = invQuad A a / (1 + c * invQuad A a) := by
  have hB : IsRidge ρ (A + outer c a) := by
    refine ⟨hA.rho_pos, hA.symm.add (isSymm_outer c a), fun x => ?_⟩
    rw [quad_add, quad_outer]
    have := hA.lower x
    have := mul_nonneg hc (sq_nonneg ⟪a, x⟫)
    linarith
  have hs : 0 < 1 + c * invQuad A a := by
    have := mul_nonneg hc (hA.invQuad_nonneg a)
    linarith
  have hsol : app (A + outer c a) ((1 + c * invQuad A a)⁻¹ • app A⁻¹ a) = a := by
    rw [app_smul_right, app_add, hA.app_inv, app_outer, ← invQuad_eq_inner hA]
    have : a + (c * invQuad A a) • a = (1 + c * invQuad A a) • a := by
      rw [add_smul, one_smul]
    rw [this, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hinv : app (A + outer c a)⁻¹ a = (1 + c * invQuad A a)⁻¹ • app A⁻¹ a := by
    have := hB.inv_app ((1 + c * invQuad A a)⁻¹ • app A⁻¹ a)
    rwa [hsol] at this
  rw [invQuad_eq_inner hB, hinv, real_inner_smul_right, ← invQuad_eq_inner hA,
    div_eq_inv_mul]

theorem det_add_outer {ρ : ℝ} {A : Mat d} (hA : IsRidge ρ A) (c : ℝ) (a : Vec d) :
    (A + outer c a).det = A.det * (1 + c * invQuad A a) := by
  have hfac : A + outer c a =
      A * (1 + Matrix.vecMulVec (c • (app A⁻¹ a).ofLp) a.ofLp) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_smul,
      ← ofLp_app, hA.app_inv, Matrix.smul_vecMulVec, outer]
  rw [hfac, Matrix.det_mul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, invQuad_eq_inner hA,
    inner_eq_dot, smul_eq_mul]

/-! ### Spectrum -/

/-- Spectral decomposition of a Gram matrix. -/
theorem exists_spectral {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) :
    ∃ (e : OrthonormalBasis (Fin d) ℝ (Vec d)) (μ : Fin d → ℝ),
      (∀ j, 0 ≤ μ j) ∧ (∀ j, app (gram c a) (e j) = μ j • e j) ∧
      (∀ j, μ j = ∑ i, c i * ⟪a i, e j⟫ ^ 2) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ b : Vec d,
        invQuad (shift (gram c a) ρ) b = ∑ j, ⟪b, e j⟫ ^ 2 / (μ j + ρ)) ∧
      (∀ ρ : ℝ, 0 < ρ → ∑ i, c i * invQuad (shift (gram c a) ρ) (a i) =
        ∑ j, μ j / (μ j + ρ)) := by
  have hT := isSymmetric_of_isSymm (isSymm_gram c a)
  set e := hT.eigenvectorBasis (finrank_euclideanSpace_fin (n := d))
  set μ := hT.eigenvalues (finrank_euclideanSpace_fin (n := d))
  have heig : ∀ j, app (gram c a) (e j) = μ j • e j := fun j => hT.apply_eigenvectorBasis _ j
  have hμ : ∀ j, μ j = ∑ i, c i * ⟪a i, e j⟫ ^ 2 := by
    intro j
    rw [← quad_gram, quad, heig, real_inner_smul_right, e.inner_eq_one, mul_one]
  have hμ0 : ∀ j, 0 ≤ μ j := fun j => by
    rw [hμ]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hinv : ∀ ρ : ℝ, 0 < ρ → ∀ b : Vec d,
      invQuad (shift (gram c a) ρ) b = ∑ j, ⟪b, e j⟫ ^ 2 / (μ j + ρ) := by
    intro ρ hρ b
    have hA := isRidge_gram hc a hρ
    rw [invQuad_eq_inner hA, ← e.sum_inner_mul_inner b]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : 0 < μ j + ρ := by linarith [hμ0 j]
    have h1 : ⟪e j, b⟫ = (μ j + ρ) * ⟪e j, app (shift (gram c a) ρ)⁻¹ b⟫ := by
      conv_lhs => rw [← hA.app_inv b]
      rw [hA.inner_symm, app_shift, heig, ← add_smul, real_inner_smul_left]
    rw [real_inner_comm b (e j)] at h1
    rw [eq_div_iff hpos.ne', sq]
    nth_rw 2 [h1]
    ring
  refine ⟨e, μ, hμ0, heig, hμ, hinv, fun ρ hρ => ?_⟩
  simp_rw [hinv ρ hρ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hμ j, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Subspaces and costs -/

theorem resid_mem (F : Subspace d) (x : Vec d) : resid F x ∈ Fᗮ := by
  exact Submodule.sub_starProjection_mem_orthogonal x

theorem norm_resid_le (F : Subspace d) (x : Vec d) : ‖resid F x‖ ≤ ‖x‖ := by
  rw [resid, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ x

theorem cost_nonneg (p : ℝ) (a : Fin n → Vec d) (F : Subspace d) : 0 ≤ cost p a F := by
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _

theorem opt_nonneg (p : ℝ) (a : Fin n → Vec d) (k : ℕ) : 0 ≤ opt p a k := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨F, _, rfl⟩
  exact cost_nonneg p a F

theorem opt_le (p : ℝ) (a : Fin n → Vec d) {k : ℕ} {F : Subspace d} (hF : finrank ℝ F ≤ k) :
    opt p a k ≤ cost p a F := by
  refine csInf_le ⟨0, ?_⟩ ⟨F, hF, rfl⟩
  rintro _ ⟨F', _, rfl⟩
  exact cost_nonneg p a F'

/-- To bound something by an increasing affine function of `OPT`, bound it for every `F`. -/
theorem le_opt {p : ℝ} {a : Fin n → Vec d} {k : ℕ} {W A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ F : Subspace d, finrank ℝ F ≤ k → W ≤ A * dim F + B * cost p a F) :
    W ≤ A * k + B * opt p a k := by
  have h' : ∀ F : Subspace d, finrank ℝ F ≤ k → W ≤ A * k + B * cost p a F := by
    intro F hF
    have : dim F ≤ k := by unfold dim; exact_mod_cast hF
    have := mul_le_mul_of_nonneg_left this hA
    linarith [h F hF]
  have hbot : finrank ℝ (⊥ : Subspace d) ≤ k := by simp
  rcases hB.eq_or_lt with hB0 | hB0
  · have := h' ⊥ hbot
    rw [← hB0] at this ⊢
    linarith
  · have : (W - A * k) / B ≤ opt p a k := by
      refine le_csInf ⟨_, ⊥, hbot, rfl⟩ ?_
      rintro _ ⟨F, hF, rfl⟩
      rw [div_le_iff₀ hB0]
      linarith [h' F hF]
    rw [div_le_iff₀ hB0] at this
    linarith

/-! ### Scalar inequalities -/

namespace MassAux

theorem rpow_two_div_half {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : (x ^ (2 / p)) ^ (p / 2) = x := by
  rw [← Real.rpow_mul hx, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]

theorem rpow_half_two_div {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : (x ^ (p / 2)) ^ (2 / p) = x := by
  rw [← Real.rpow_mul hx, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]

theorem rpow_theta_mul {p w : ℝ} (hw : 0 < w) : w ^ theta p * w ^ (2 / p) = w := by
  rw [← Real.rpow_add hw, theta, sub_add_cancel, Real.rpow_one]

theorem theta_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ theta p := by
  unfold theta
  rw [sub_nonneg, div_le_one (by linarith)]
  exact hp

end MassAux

theorem rho_rpow {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) : rho p lam ^ (p / 2) = lam := by
  exact rpow_two_div_half hp hlam.le

/-- `(‖x‖² / ρ)^(p/2) = ‖x‖^p / λ`. -/
theorem sq_div_rho_rpow {p lam t : ℝ} (hp : 0 < p) (hlam : 0 < lam) (ht : 0 ≤ t) :
    (t ^ 2 / rho p lam) ^ (p / 2) = t ^ p / lam := by
  rw [Real.div_rpow (sq_nonneg t) (rho_pos hlam).le, rho_rpow hp hlam, ← Real.rpow_natCast,
    ← Real.rpow_mul ht]
  congr 2
  push_cast
  ring

theorem IsRLW.q_eq {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ} (hs : Setting p lam a)
    (h : IsRLW p lam a w) (i : Fin n) : q p lam a w i = w i ^ (2 / p) := by
  have hp : 0 < p := by linarith [hs.one_le]
  have hq : 0 ≤ q p lam a w i :=
    (isRidge_M hs.lam_pos a w fun i => (h.pos i).le).invQuad_nonneg _
  rw [h.fixed i, rpow_half_two_div hp hq]

theorem IsRLW.tau_eq {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ} (hs : Setting p lam a)
    (h : IsRLW p lam a w) (i : Fin n) : tau p lam a w i = w i := by
  rw [tau, h.q_eq hs i, rpow_theta_mul (h.pos i)]

theorem IsRLW.oneSided {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ} (hs : Setting p lam a)
    (h : IsRLW p lam a w) : IsOneSided p lam 1 a w := by
  exact ⟨h.pos, fun i => by rw [h.tau_eq hs i, one_mul]⟩

theorem IsOneSided.q_le {p lam β : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}
    (h : IsOneSided p lam β a w) (i : Fin n) : q p lam a w i ≤ β * w i ^ (2 / p) := by
  have hw := h.pos i
  have hc : 0 < w i ^ theta p := Real.rpow_pos_of_pos hw _
  refine le_of_mul_le_mul_left ?_ hc
  rw [mul_left_comm, rpow_theta_mul hw]
  exact h.le i

namespace MassAux

theorem young_aux {p W T : ℝ} (hp : 2 ≤ p) (hW : 0 ≤ W) (hT : 0 ≤ T) :
    W ^ theta p * T ^ (2 / p) ≤ theta p * W + 2 / p * T :=
  Real.geom_mean_le_arith_mean2_weighted (theta_nonneg hp) (by positivity) hW hT
    (by unfold theta; ring)

end MassAux

/-- Hölder: `∑ w_i^ϑ t_i^(2/p) ≤ W^ϑ (∑ t_i)^(2/p)` for `p ≥ 2`. -/
theorem holder_sum {p : ℝ} (hp : 2 ≤ p) {w t : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ t i) :
    ∑ i, w i ^ theta p * t i ^ (2 / p) ≤ mass w ^ theta p * (∑ i, t i) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hr : 2 / p ≠ 0 := by positivity
  have hθ := theta_nonneg hp
  have hW0 : 0 ≤ mass w := Finset.sum_nonneg fun i _ => hw i
  have hT0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht i
  rcases hp.eq_or_lt with hp2 | hp2
  · subst hp2
    simp [theta]
  have hθ' : theta p ≠ 0 := by
    unfold theta
    rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hp0.ne']
    exact hp2.ne
  rcases hT0.eq_or_lt with hT | hT
  · rw [← hT, Real.zero_rpow hr, mul_zero]
    have : ∀ i ∈ univ, t i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht i).mp hT.symm
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    rw [this i hi, Real.zero_rpow hr, mul_zero]
  rcases hW0.eq_or_lt with hW | hW
  · rw [← hW, Real.zero_rpow hθ', zero_mul]
    have : ∀ i ∈ univ, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp hW.symm
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    rw [this i hi, Real.zero_rpow hθ', zero_mul]
  have hpos : 0 < mass w ^ theta p * (∑ i, t i) ^ (2 / p) :=
    mul_pos (Real.rpow_pos_of_pos hW _) (Real.rpow_pos_of_pos hT _)
  rw [← div_le_one hpos, Finset.sum_div]
  calc ∑ i, w i ^ theta p * t i ^ (2 / p) / (mass w ^ theta p * (∑ i, t i) ^ (2 / p))
      ≤ ∑ i, (theta p * (w i / mass w) + 2 / p * (t i / ∑ i, t i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := young_aux hp (div_nonneg (hw i) hW0) (div_nonneg (ht i) hT0)
        rw [Real.div_rpow (hw i) hW0, Real.div_rpow (ht i) hT0, div_mul_div_comm] at this
        exact this
    _ = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
          ← Finset.sum_div, div_self hT.ne']
        change theta p * (mass w / mass w) + _ = 1
        rw [div_self hW.ne', theta]
        ring

/-- Young: `W^ϑ T^(2/p) ≤ ϑ W + (2/p) T` for `p ≥ 2`. -/
theorem young_mass {p W T : ℝ} (hp : 2 ≤ p) (hW : 0 ≤ W) (hT : 0 ≤ T) :
    W ^ theta p * T ^ (2 / p) ≤ theta p * W + 2 / p * T := by
  exact young_aux hp hW hT

set_option linter.unusedVariables false in
/-- The scalar core of Theorem 1.2 and Lemma 5.4. Here `o i` is the outer part of `w i` and
`t i = ‖Q_F a i‖^p / λ`. -/
theorem mass_of_split {p D : ℝ} (hp : 0 < p) (hD : 0 ≤ D) {w o t : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (ht : ∀ i, 0 ≤ t i) (ho : ∀ i, o i ≤ w i)
    (hot : ∀ i, o i ≤ w i ^ theta p * t i ^ (2 / p))
    (hin : ∑ i, (w i - o i) ≤ D) :
    mass w ≤ bp p * D + ∑ i, t i := by
  rw [Finset.sum_sub_distrib] at hin
  change mass w - _ ≤ D at hin
  rcases le_or_gt p 2 with hp2 | hp2
  · have hbp : bp p = 1 := max_eq_left (by linarith)
    have hr : 1 ≤ 2 / p := by rw [le_div_iff₀ hp]; linarith
    have : ∑ i, o i ≤ ∑ i, t i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases le_total (w i) (t i) with hle | hle
      · exact (ho i).trans hle
      · refine (hot i).trans ?_
        have hwi := hw i
        have h1 : w i ^ theta p * t i ^ (2 / p) = w i * (t i / w i) ^ (2 / p) := by
          rw [theta, Real.rpow_sub hwi, Real.rpow_one, Real.div_rpow (ht i) hwi.le]
          ring
        rw [h1]
        calc w i * (t i / w i) ^ (2 / p) ≤ w i * (t i / w i) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_self_of_le_one (div_nonneg (ht i) hwi.le)
                  ((div_le_one hwi).mpr hle) hr) hwi.le
          _ = t i := by field_simp
    rw [hbp]
    linarith
  · have hbp : bp p = p / 2 := max_eq_right (by linarith)
    have h1 : ∑ i, o i ≤ ∑ i, (theta p * w i + 2 / p * t i) :=
      Finset.sum_le_sum fun i _ => (hot i).trans (young_mass hp2.le (hw i).le (ht i))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    change _ ≤ theta p * mass w + _ at h1
    have h2 : 2 / p * mass w ≤ D + 2 / p * ∑ i, t i := by
      unfold theta at h1
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ p / 2 by positivity)
    have h4 : p / 2 * (2 / p) = 1 := by field_simp
    rw [mul_add, ← mul_assoc, ← mul_assoc, h4, one_mul, one_mul] at h3
    rw [hbp]
    exact h3

end RidgeLewis
