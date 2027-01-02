import RidgeLewis.Geom

/-! # Helpers for `Online.lean`: restricted inverse quadratic forms and a flag potential -/

namespace RidgeLewis.OnlineAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {ρ : ℝ} {A A' : Mat d} {V : Subspace d} {b x y : Vec d}

theorem app_add (A B : Mat d) (x : Vec d) : app (A + B) x = app A x + app B x := by
  simp [app]

theorem app_vadd (A : Mat d) (x y : Vec d) : app A (x + y) = app A x + app A y := by
  simp [app]

theorem app_vsub (A : Mat d) (x y : Vec d) : app A (x - y) = app A x - app A y := by
  simp [app]

theorem app_vsmul (A : Mat d) (c : ℝ) (x : Vec d) : app A (c • x) = c • app A x := by
  simp [app]

theorem app_vzero (A : Mat d) : app A 0 = 0 := by
  simp [app]

theorem symm' (hA : IsRidge ρ A) (x y : Vec d) : ⟪app A x, y⟫ = ⟪app A y, x⟫ := by
  rw [← hA.inner_symm, real_inner_comm]

theorem quad_eq' (A : Mat d) (x : Vec d) : quad A x = ⟪app A x, x⟫ := real_inner_comm _ _

theorem quad_nonneg' (hA : IsRidge ρ A) (x : Vec d) : 0 ≤ quad A x :=
  le_trans (mul_nonneg hA.rho_pos.le (sq_nonneg _)) (hA.lower x)

theorem eq_zero_of_quad (hA : IsRidge ρ A) (h : quad A x ≤ 0) : x = 0 := by
  have h1 := hA.lower x
  have h2 : ‖x‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by linarith) hA.rho_pos
  have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
  exact norm_eq_zero.mp this

/-- `x` maximizes `2⟨b,x⟩ - xᵀAx` over `V`. -/
def Sol (A : Mat d) (V : Subspace d) (b x : Vec d) : Prop :=
  x ∈ V ∧ ∀ y ∈ V, ⟪app A x, y⟫ = ⟪b, y⟫

theorem exists_sol (hA : IsRidge ρ A) (V : Subspace d) (b : Vec d) : ∃ x, Sol A V b x := by
  let T : V →ₗ[ℝ] V :=
    (V.orthogonalProjectionOnto : Vec d →ₗ[ℝ] V) ∘ₗ (Matrix.toEuclideanLin A) ∘ₗ V.subtype
  have hT : ∀ (x y : V), ⟪T x, y⟫ = ⟪app A x, (y : Vec d)⟫ := fun x y =>
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y _
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 := hT x x
    rw [hx, inner_zero_left, ← quad_eq'] at h1
    exact Subtype.ext (eq_zero_of_quad hA h1.symm.le)
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj (V.orthogonalProjectionOnto b)
  refine ⟨x, x.2, fun y hy => ?_⟩
  have h1 := hT x ⟨y, hy⟩
  rw [hx, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h1
  exact h1.symm

noncomputable def sol (A : Mat d) (V : Subspace d) (b : Vec d) : Vec d :=
  Classical.epsilon (Sol A V b)

/-- The inverse quadratic form of `A` restricted to `V`. -/
noncomputable def rq (A : Mat d) (V : Subspace d) (b : Vec d) : ℝ := ⟪b, sol A V b⟫

theorem sol_spec (hA : IsRidge ρ A) (V : Subspace d) (b : Vec d) : Sol A V b (sol A V b) :=
  Classical.epsilon_spec (exists_sol hA V b)

theorem Sol.quad_eq (h : Sol A V b x) : quad A x = ⟪b, x⟫ := by
  rw [quad_eq', h.2 x h.1]

theorem Sol.symm (hA : IsRidge ρ A) {b' x' : Vec d} (h : Sol A V b x) (h' : Sol A V b' x') :
    ⟪b, x'⟫ = ⟪b', x⟫ := by
  rw [← h.2 x' h'.1, ← h'.2 x h.1, symm' hA]

theorem Sol.rq_eq (hA : IsRidge ρ A) (h : Sol A V b x) : rq A V b = ⟪b, x⟫ :=
  ((sol_spec hA V b).symm hA h).symm

theorem rq_nonneg (hA : IsRidge ρ A) (V : Subspace d) (b : Vec d) : 0 ≤ rq A V b := by
  rw [rq, ← (sol_spec hA V b).quad_eq]
  exact quad_nonneg' hA _

theorem rq_sq_le (hA : IsRidge ρ A) (b : Vec d) (hy : y ∈ V) :
    ⟪b, y⟫ ^ 2 ≤ rq A V b * quad A y := by
  have h := sol_spec hA V b
  rw [rq]
  set x := sol A V b
  set s := ⟪b, x⟫ with hs
  set t := ⟪b, y⟫ with ht
  set r := quad A y with hr
  have hxx : ⟪app A x, x⟫ = s := h.2 x h.1
  have hxy : ⟪app A x, y⟫ = t := h.2 y hy
  have hyx : ⟪app A y, x⟫ = t := by rw [symm' hA, hxy]
  have hyy : ⟪app A y, y⟫ = r := (quad_eq' A y).symm
  have hs0 : 0 ≤ s := hxx ▸ quad_eq' A x ▸ quad_nonneg' hA x
  rcases hs0.eq_or_lt with h0 | h0
  · have hx0 : x = 0 := eq_zero_of_quad hA (by rw [quad_eq', hxx, ← h0])
    have : t = 0 := by rw [← hxy, hx0, app_vzero, inner_zero_left]
    rw [this, ← h0]; simp
  · have h1 := quad_nonneg' hA (t • x - s • y)
    rw [quad_eq'] at h1
    simp only [app_vsub, app_vsmul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hxx, hxy, hyx, hyy] at h1
    have h2 : 0 ≤ s * (s * r - t ^ 2) := by nlinarith
    have h3 := (mul_nonneg_iff_of_pos_left h0).mp h2
    linarith

theorem rq_top (hA : IsRidge ρ A) (b : Vec d) : rq A ⊤ b = invQuad A b := by
  have h : Sol A ⊤ b (app A⁻¹ b) := ⟨Submodule.mem_top, fun y _ => by rw [hA.app_inv]⟩
  rw [h.rq_eq hA]; rfl

theorem rq_le_mul {ρ' γ : ℝ} (hA : IsRidge ρ A) (hA' : IsRidge ρ' A') (hγ : 0 ≤ γ)
    (hle : ∀ x, quad A' x ≤ γ * quad A x) (V : Subspace d) (b : Vec d) :
    rq A V b ≤ γ * rq A' V b := by
  have h := sol_spec hA V b
  have h1 : rq A V b ^ 2 ≤ rq A' V b * quad A' (sol A V b) := rq_sq_le hA' b h.1
  have h2 : quad A' (sol A V b) ≤ γ * rq A V b := by
    rw [rq, ← h.quad_eq]; exact hle _
  have h3 := mul_le_mul_of_nonneg_left h2 (rq_nonneg hA' V b)
  rcases (rq_nonneg hA V b).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hγ (rq_nonneg hA' V b)
  · refine le_of_mul_le_mul_left ?_ h0
    calc rq A V b * rq A V b = rq A V b ^ 2 := by ring
      _ ≤ _ := h1
      _ ≤ _ := h3
      _ = _ := by ring

theorem rq_le_resid (hA : IsRidge ρ A) {F : Subspace d} (hV : V ≤ Fᗮ) (b : Vec d) :
    ρ * rq A V b ≤ ‖resid F b‖ ^ 2 := by
  have h := sol_spec hA V b
  have hlow := hA.lower (sol A V b)
  rw [h.quad_eq] at hlow
  change _ ≤ rq A V b at hlow
  have hin : rq A V b = ⟪resid F b, sol A V b⟫ := by
    rw [rq, resid, inner_sub_left,
      Submodule.inner_right_of_mem_orthogonal (F.starProjection_apply_mem b) (hV h.1), sub_zero]
  have hcs : rq A V b ≤ ‖resid F b‖ * ‖sol A V b‖ := hin ▸ real_inner_le_norm _ _
  have hρ := hA.rho_pos
  rcases (rq_nonneg hA V b).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    have h4 : rq A V b ^ 2 ≤ (‖resid F b‖ * ‖sol A V b‖) ^ 2 :=
      pow_le_pow_left₀ h0.le hcs 2
    have h5 := mul_le_mul_of_nonneg_left h4 hρ.le
    have h6 := mul_le_mul_of_nonneg_left hlow (sq_nonneg ‖resid F b‖)
    nlinarith

theorem rq_pos (hA : IsRidge ρ A) (hy : y ∈ V) (hb : ⟪b, y⟫ ≠ 0) : 0 < rq A V b := by
  rcases (rq_nonneg hA V b).eq_or_lt with h0 | h0
  · have h1 := rq_sq_le hA b hy
    rw [← h0, zero_mul] at h1
    exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h1 (sq_nonneg _))) hb
  · exact h0

/-- `A'` acts as `A + c a aᵀ`. -/
def Upd (A A' : Mat d) (c : ℝ) (a : Vec d) : Prop :=
  ∀ x, app A' x = app A x + (c * ⟪a, x⟫) • a

theorem den_pos (hA : IsRidge ρ A) {c : ℝ} (hc : 0 ≤ c) (V : Subspace d) (a : Vec d) :
    0 < 1 + c * rq A V a := by
  have := mul_nonneg hc (rq_nonneg hA V a); linarith

theorem rq_upd (hA : IsRidge ρ A) (hA' : IsRidge ρ A') {c : ℝ} (hc : 0 ≤ c) {a : Vec d}
    (hu : Upd A A' c a) (V : Subspace d) (b : Vec d) :
    rq A' V b * (1 + c * rq A V a) =
      rq A V b * (1 + c * rq A V a) - c * ⟪a, sol A V b⟫ ^ 2 := by
  have hD := den_pos hA hc V a
  have hz := sol_spec hA V a
  have hx := sol_spec hA V b
  have hsym : ⟪b, sol A V a⟫ = ⟪a, sol A V b⟫ := hx.symm hA hz
  rw [rq] at hD ⊢
  rw [rq, rq]
  set z := sol A V a
  set x := sol A V b
  set D := 1 + c * ⟪a, z⟫ with hDdef
  obtain ⟨k, hk⟩ : ∃ k, k * D = c * ⟪a, x⟫ := ⟨c * ⟪a, x⟫ / D, div_mul_cancel₀ _ hD.ne'⟩
  have hk' : c * (⟪a, x⟫ - k * ⟪a, z⟫) = k := by
    rw [hDdef] at hk; linear_combination -hk
  have hsol : Sol A' V b (x - k • z) := by
    refine ⟨V.sub_mem hx.1 (V.smul_mem k hz.1), fun y hy => ?_⟩
    rw [hu (x - k • z)]
    simp only [app_vsub, app_vsmul, inner_add_left, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hx.2 y hy, hz.2 y hy, hk']
    ring
  rw [show ⟪b, sol A' V b⟫ = _ from hsol.rq_eq hA', inner_sub_right, real_inner_smul_right, hsym]
  linear_combination (-⟪a, x⟫) * hk

theorem rq_upd_self (hA : IsRidge ρ A) (hA' : IsRidge ρ A') {c : ℝ} (hc : 0 ≤ c) {a : Vec d}
    (hu : Upd A A' c a) (V : Subspace d) :
    rq A' V a * (1 + c * rq A V a) = rq A V a := by
  rw [rq_upd hA hA' hc hu]
  change rq A V a * (1 + c * rq A V a) - c * rq A V a ^ 2 = _
  ring

/-- Remove the direction `u`. -/
noncomputable def cut (V : Subspace d) (u : Vec d) : Subspace d :=
  V ⊓ (Submodule.span ℝ {u})ᗮ

theorem mem_cut {u : Vec d} : y ∈ cut V u ↔ y ∈ V ∧ ⟪u, y⟫ = 0 := by
  rw [cut, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem rq_cut (hA : IsRidge ρ A) {u : Vec d} (hs : 0 < rq A V u) (b : Vec d) :
    rq A (cut V u) b * rq A V u = rq A V b * rq A V u - ⟪b, sol A V u⟫ ^ 2 := by
  have hz := sol_spec hA V u
  have hx := sol_spec hA V b
  have hsym : ⟪u, sol A V b⟫ = ⟪b, sol A V u⟫ := hz.symm hA hx
  rw [rq] at hs
  rw [rq, rq, rq]
  set z := sol A V u
  set x := sol A V b
  obtain ⟨k, hk⟩ : ∃ k, k * ⟪u, z⟫ = ⟪b, z⟫ := ⟨⟪b, z⟫ / ⟪u, z⟫, div_mul_cancel₀ _ hs.ne'⟩
  have hsol : Sol A (cut V u) b (x - k • z) := by
    refine ⟨mem_cut.mpr ⟨V.sub_mem hx.1 (V.smul_mem k hz.1), ?_⟩, fun y hy => ?_⟩
    · rw [inner_sub_right, real_inner_smul_right, hk, hsym, sub_self]
    · obtain ⟨hy1, hy2⟩ := mem_cut.mp hy
      rw [app_vsub, app_vsmul, inner_sub_left, real_inner_smul_left, hx.2 y hy1, hz.2 y hy1,
        hy2]
      ring
  rw [show ⟪b, sol A (cut V u) b⟫ = _ from hsol.rq_eq hA, inner_sub_right, real_inner_smul_right]
  linear_combination (-⟪b, z⟫) * hk

theorem rq_cut_dep (hA : IsRidge ρ A) {u : Vec d} (hu : ∀ y ∈ V, ⟪u, y⟫ = 0) (b : Vec d) :
    rq A (cut V u) b = rq A V b := by
  have hx := sol_spec hA V b
  have hsol : Sol A (cut V u) b (sol A V b) :=
    ⟨mem_cut.mpr ⟨hx.1, hu _ hx.1⟩, fun y hy => hx.2 y (mem_cut.mp hy).1⟩
  exact hsol.rq_eq hA

theorem rq_cut_le (hA : IsRidge ρ A) (V : Subspace d) (u b : Vec d) :
    rq A (cut V u) b ≤ rq A V b := by
  by_cases hu : ∀ y ∈ V, ⟪u, y⟫ = 0
  · exact (rq_cut_dep hA hu b).le
  · simp only [not_forall] at hu
    obtain ⟨y, hy, hne⟩ := hu
    have hs := rq_pos hA hy hne
    have h := rq_cut hA hs b
    refine le_of_mul_le_mul_right ?_ hs
    rw [h]; linarith [sq_nonneg ⟪b, sol A V u⟫]

/-- The space left after removing every direction in the list. -/
noncomputable def cutAll : List (Vec d) → Subspace d → Subspace d
  | [], V => V
  | u :: l, V => cutAll l (cut V u)

open Classical in
/-- The product of successive Schur complements along the flag, i.e. a Gram determinant. -/
noncomputable def pot : List (Vec d) → Subspace d → Mat d → ℝ
  | [], _, _ => 1
  | u :: l, V, A => (if ∀ y ∈ V, ⟪u, y⟫ = 0 then 1 else rq A V u) * pot l (cut V u) A

theorem mem_cutAll (l : List (Vec d)) (V : Subspace d) :
    y ∈ cutAll l V ↔ y ∈ V ∧ ∀ u ∈ l, ⟪u, y⟫ = 0 := by
  induction l generalizing V with
  | nil => simp [cutAll]
  | cons u l ih => rw [cutAll, ih, mem_cut]; simp [and_assoc]

theorem rq_pos_of (hA : IsRidge ρ A) {u : Vec d} (hu : ¬ ∀ y ∈ V, ⟪u, y⟫ = 0) :
    0 < rq A V u := by
  simp only [not_forall] at hu
  obtain ⟨y, hy, hne⟩ := hu
  exact rq_pos hA hy hne

theorem rq_cutAll_le (hA : IsRidge ρ A) (l : List (Vec d)) (V : Subspace d) (b : Vec d) :
    rq A (cutAll l V) b ≤ rq A V b := by
  induction l generalizing V with
  | nil => exact le_rfl
  | cons u l ih => exact (ih _).trans (rq_cut_le hA V u b)

theorem pot_pos (hA : IsRidge ρ A) (l : List (Vec d)) (V : Subspace d) : 0 < pot l V A := by
  induction l generalizing V with
  | nil => exact one_pos
  | cons u l ih =>
    rw [pot]
    refine mul_pos ?_ (ih _)
    split_ifs with hu
    · exact one_pos
    · exact rq_pos_of hA hu

theorem pot_le_mul {γ : ℝ} (hA : IsRidge ρ A) (hA' : IsRidge ρ A') (hγ : 1 ≤ γ)
    (hle : ∀ x, quad A' x ≤ γ * quad A x) (l : List (Vec d)) (V : Subspace d) :
    pot l V A ≤ γ ^ l.length * pot l V A' := by
  have hγ0 : 0 ≤ γ := by linarith
  induction l generalizing V with
  | nil => simp [pot]
  | cons u l ih =>
    rw [pot, pot, List.length_cons, pow_succ]
    have h1 := ih (cut V u)
    have hP := (pot_pos hA l (cut V u)).le
    have hP' := (pot_pos hA' l (cut V u)).le
    split_ifs with hu
    · have : γ ^ l.length * pot l (cut V u) A' ≤ γ ^ l.length * γ * pot l (cut V u) A' := by
        have : 0 ≤ γ ^ l.length * pot l (cut V u) A' := by positivity
        nlinarith
      linarith
    · have h2 := rq_le_mul hA hA' hγ0 hle V u
      have h3 := (rq_nonneg hA' V u)
      calc rq A V u * pot l (cut V u) A
          ≤ (γ * rq A' V u) * (γ ^ l.length * pot l (cut V u) A') :=
            mul_le_mul h2 h1 hP (by positivity)
        _ = _ := by ring

theorem pot_upd (hA : IsRidge ρ A) (hA' : IsRidge ρ A') {c : ℝ} (hc : 0 ≤ c) {a : Vec d}
    (hup : Upd A A' c a) (l : List (Vec d)) (V : Subspace d) :
    pot l V A' * (1 + c * rq A V a) = pot l V A * (1 + c * rq A (cutAll l V) a) := by
  induction l generalizing V with
  | nil => simp [pot, cutAll]
  | cons u l ih =>
    rw [pot, pot, cutAll]
    have h1 := ih (cut V u)
    split_ifs with hu
    · rw [← rq_cut_dep hA hu a]; linear_combination h1
    · have hs := rq_pos_of hA hu
      have h2 := rq_upd hA hA' hc hup V u
      have h3 := rq_cut hA hs a
      have h4 : rq A' V u * (1 + c * rq A V a) = rq A V u * (1 + c * rq A (cut V u) a) := by
        rw [h2]; linear_combination (-c) * h3
      linear_combination pot l (cut V u) A' * h4 + rq A V u * h1

/-- A list of `dim F` vectors whose common orthogonal complement lies in `Fᗮ`. -/
theorem exists_flag (F : Subspace d) :
    ∃ l : List (Vec d), l.length = finrank ℝ F ∧ cutAll l ⊤ ≤ Fᗮ := by
  let B := Module.finBasis ℝ F
  refine ⟨List.ofFn fun i => (B i : Vec d), List.length_ofFn, fun y hy => ?_⟩
  rw [mem_cutAll] at hy
  rw [Submodule.mem_orthogonal]
  intro v hv
  have hsum := congrArg (fun z : F => (z : Vec d)) (B.sum_repr ⟨v, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
  rw [← hsum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_left, hy.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩), mul_zero]

/-- The inner part of one step is paid by the drop of `log pot`. -/
theorem step_le (hA : IsRidge ρ A) (hA' : IsRidge ρ A') {c : ℝ} (hc : 0 ≤ c) {a : Vec d}
    (hup : Upd A A' c a) (l : List (Vec d)) :
    c * invQuad A' a - c * rq A' (cutAll l ⊤) a ≤ log (pot l ⊤ A) - log (pot l ⊤ A') := by
  rw [← rq_top hA']
  set W := cutAll l ⊤
  have hP := pot_pos hA l ⊤
  have hP' := pot_pos hA' l ⊤
  have hD0 := den_pos hA hc ⊤ a
  have hD1 := den_pos hA hc W a
  have hle : rq A W a ≤ rq A ⊤ a := rq_cutAll_le hA l ⊤ a
  have e := pot_upd hA hA' hc hup l ⊤
  have e0 := rq_upd_self hA hA' hc hup ⊤
  have e1 := rq_upd_self hA hA' hc hup W
  have hn1 := rq_nonneg hA' W a
  rw [← log_div hP.ne' hP'.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hP hP'))
  rw [inv_div]
  set D0 := 1 + c * rq A ⊤ a with hD0d
  set D1 := 1 + c * rq A W a with hD1d
  have hr : pot l ⊤ A' / pot l ⊤ A = D1 / D0 := by
    rw [div_eq_div_iff hP.ne' hD0.ne']
    rw [e]; ring
  rw [hr]
  refine le_of_mul_le_mul_right ?_ hD0
  have hR : (1 - D1 / D0) * D0 = D0 - D1 := by field_simp
  rw [hR]
  have hDD : D1 ≤ D0 := by rw [hD0d, hD1d]; nlinarith
  have h5 : c * rq A' W a * D1 ≤ c * rq A' W a * D0 :=
    mul_le_mul_of_nonneg_left hDD (mul_nonneg hc hn1)
  have h6 : c * rq A' ⊤ a * D0 = D0 - 1 := by rw [mul_assoc, e0, hD0d]; ring
  have h7 : c * rq A' W a * D1 = D1 - 1 := by rw [mul_assoc, e1, hD1d]; ring
  linarith

end RidgeLewis.OnlineAux
