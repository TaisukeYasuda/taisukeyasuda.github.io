import RidgeLewis.Prob
import RidgeLewis.Bicriteria

namespace RidgeLewis.CoreAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ}

/-! ### Specializations to `p = 1` -/

theorem theta_one : theta 1 = -1 := by norm_num [theta]

theorem rpow_theta_one (x : ℝ) : x ^ theta 1 = x⁻¹ := by rw [theta_one, rpow_neg_one]

theorem rho_one (lam : ℝ) : rho 1 lam = lam ^ 2 := by
  unfold rho; rw [div_one, rpow_two]

theorem bp_one : bp 1 = 1 := by norm_num [bp]

theorem cost_one (a : Fin n → Vec d) (F : Subspace d) :
    cost 1 a F = ∑ i, ‖resid F (a i)‖ := by simp [cost]

theorem quad_one (lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (x : Vec d) :
    quad (M 1 lam a w) x = (∑ i, ⟪a i, x⟫ ^ 2 / w i) + lam ^ 2 * ‖x‖ ^ 2 := by
  rw [quad_M, rho_one]
  congr 1
  exact sum_congr rfl fun i _ => by rw [rpow_theta_one, div_eq_inv_mul]

theorem q_one {lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ} (hs : Setting 1 lam a)
    (hw : IsRLW 1 lam a w) (i : Fin n) : invQuad (M 1 lam a w) (a i) = w i ^ 2 := by
  have := hw.q_eq hs i
  rw [div_one, rpow_two] at this
  exact this

theorem mass_one {lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ} (hs : Setting 1 lam a)
    (hw : IsRLW 1 lam a w) {k : ℕ} (hk : opt 1 a k ≤ lam * k) : mass w ≤ 2 * k := by
  have := mass_bound_scale hs hw hk
  rw [bp_one] at this
  linarith

theorem n_pos {a : Fin n → Vec d} {k : ℕ} (h : 0 < opt 1 a k) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := opt_le 1 a (k := k) (F := ⊥) (by simp)
    simp [cost] at this
    linarith
  · exact hn

theorem half_le_log {x : ℝ} (hx : 2 ≤ x) : 1 / 2 ≤ log x := by
  have h1 := log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have h2 := log_two_gt_d9
  linarith

theorem half_le_log_n (hn : 0 < n) : 1 / 2 ≤ log (2 * n) := by
  apply half_le_log
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem abs_le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : |x| ≤ y :=
  abs_le_of_sq_le_sq h hy

/-! ### Expectations -/

theorem bernProb_nonneg {pr : Fin n → ℝ} (hpr : IsProb pr) (s : Fin n → Bool) :
    0 ≤ bernProb pr s := by
  apply prod_nonneg
  intro i _
  split_ifs
  · exact (hpr i).1.le
  · linarith [(hpr i).2]

theorem bernWeight_nonneg {pr : Fin n → ℝ} (hpr : IsProb pr) (s : Fin n → Bool) (i : Fin n) :
    0 ≤ bernWeight pr s i := by
  unfold bernWeight
  split_ifs
  · exact inv_nonneg.2 (hpr i).1.le
  · exact le_rfl

theorem bexp_mono {pr : Fin n → ℝ} (hpr : IsProb pr) {f g : (Fin n → Bool) → ℝ}
    (h : ∀ s, f s ≤ g s) : bexp pr f ≤ bexp pr g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (bernProb_nonneg hpr s)

theorem bexp_add (pr : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    bexp pr (fun s => f s + g s) = bexp pr f + bexp pr g := by
  simp only [bexp, mul_add, sum_add_distrib]

theorem bexp_mul (pr : Fin n → ℝ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    bexp pr (fun s => c * f s) = c * bexp pr f := by
  simp only [bexp, mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem bexp_congr (pr : Fin n → ℝ) {f g : (Fin n → Bool) → ℝ} (h : ∀ s, f s = g s) :
    bexp pr f = bexp pr g := by rw [funext h]

/-- Expectation over the sample and the signs. -/
noncomputable def sbexp (pr : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  bexp pr fun s => sexp fun σ => f fun i => σ i * bernWeight pr s i

theorem half_isProb : IsProb (fun _ : Fin n => (1 / 2 : ℝ)) := fun _ => by norm_num

theorem sbexp_mono {pr : Fin n → ℝ} (hpr : IsProb pr) {f g : (Fin n → ℝ) → ℝ}
    (h : ∀ γ, f γ ≤ g γ) : sbexp pr f ≤ sbexp pr g :=
  bexp_mono hpr fun _ => bexp_mono half_isProb fun _ => h _

theorem sbexp_add (pr : Fin n → ℝ) (f g : (Fin n → ℝ) → ℝ) :
    sbexp pr (fun γ => f γ + g γ) = sbexp pr f + sbexp pr g := by
  simp only [sbexp, sexp, bexp_add]

theorem sbexp_mul (pr : Fin n → ℝ) (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    sbexp pr (fun γ => c * f γ) = c * sbexp pr f := by
  simp only [sbexp, sexp, bexp_mul]

theorem sbexp_quad {pr : Fin n → ℝ} (hpr : IsProb pr) (u : Fin n → Vec d) (A : Mat d) :
    sbexp pr (fun γ => quad A (∑ i, γ i • u i)) = ∑ i, quad A (u i) / pr i :=
  bexp_quad_le hpr u A

theorem sbexp_supAbs {T : Type} [Fintype T] [Nonempty T] {pr : Fin n → ℝ}
    (hpr : IsProb pr) (b : T → Fin n → ℝ) {B V : ℝ} (hB : 0 < B) (hV : 0 ≤ V)
    (hb : ∀ t i, |b t i| ≤ B * pr i) (hv : ∀ t, ∑ i, b t i ^ 2 / pr i ≤ V) :
    sbexp pr (fun γ => supAbs (fun t => ∑ i, γ i * b t i) ^ 2) ≤
      100 * (V * log (2 * Fintype.card T) + B ^ 2 * log (2 * Fintype.card T) ^ 2) :=
  bexp_supAbs_sq_le hpr b hB hV hb hv

noncomputable def e1 : Vec 1 := EuclideanSpace.single 0 1

theorem quad_e1 (t : ℝ) : quad (outer 1 e1) (t • e1) = t ^ 2 := by
  have : ⟪e1, e1⟫ = 1 := by simp [e1]
  rw [quad_outer, real_inner_smul_right, this]; ring

theorem sbexp_sq {pr : Fin n → ℝ} (hpr : IsProb pr) (u : Fin n → ℝ) :
    sbexp pr (fun γ => (∑ i, γ i * u i) ^ 2) = ∑ i, u i ^ 2 / pr i := by
  have h := sbexp_quad hpr (fun i => u i • e1) (outer 1 e1)
  simp only [smul_smul, ← sum_smul, quad_e1] at h
  exact h

/-! ### supAbs -/

theorem le_supAbs {T : Type} [Fintype T] [Nonempty T] (f : T → ℝ) (t : T) :
    |f t| ≤ supAbs f :=
  le_sup' (fun t => |f t|) (mem_univ t)

theorem supAbs_nonneg {T : Type} [Fintype T] [Nonempty T] (f : T → ℝ) : 0 ≤ supAbs f :=
  (abs_nonneg _).trans (le_supAbs f (Classical.arbitrary T))

theorem supAbs_sq_le {T : Type} [Fintype T] [Nonempty T] {f : T → ℝ} {B : ℝ}
    (h : ∀ t, f t ^ 2 ≤ B) : supAbs f ^ 2 ≤ B := by
  obtain ⟨t, _, ht⟩ := exists_mem_eq_sup' (univ_nonempty (α := T)) (fun t => |f t|)
  unfold supAbs
  rw [ht, sq_abs]
  exact h t

/-! ### Masking surely kept rows -/

noncomputable def mask (pr : Fin n → ℝ) (i : Fin n) : ℝ := if pr i < 1 then 1 else 0

theorem mask_nonneg (pr : Fin n → ℝ) (i : Fin n) : 0 ≤ mask pr i := by
  unfold mask; split_ifs <;> norm_num

theorem mask_sq (pr : Fin n → ℝ) (i : Fin n) : mask pr i ^ 2 = mask pr i := by
  unfold mask; split_ifs <;> norm_num

/-- Masked sampling error. -/
noncomputable def err (pr : Fin n → ℝ) (s : Fin n → Bool) (r : Fin n → ℝ) : ℝ :=
  ∑ i, (bernWeight pr s i - 1) * (mask pr i * |r i|)

theorem err_eq {pr : Fin n → ℝ} (hpr : IsProb pr) {s : Fin n → Bool} (hs : bernProb pr s ≠ 0)
    (r : Fin n → ℝ) : err pr s r = ∑ i, (bernWeight pr s i - 1) * |r i| := by
  refine sum_congr rfl fun i _ => ?_
  unfold mask
  split_ifs with h
  · rw [one_mul]
  · have h1 : pr i = 1 := le_antisymm (hpr i).2 (not_lt.1 h)
    cases hsi : s i
    · exfalso
      apply hs
      exact prod_eq_zero (mem_univ i) (by simp [hsi, h1])
    · simp [bernWeight, hsi, h1]

end RidgeLewis.CoreAux
