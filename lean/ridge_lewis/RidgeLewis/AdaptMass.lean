import RidgeLewis.AdaptMassAux

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RidgeLewis.AdaptAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ}

structure Hyp (p : ℝ) (k : ℕ) (a : Fin n → Vec d) (w : Fin n → ℝ) (σ κ : ℝ) : Prop where
  hp : 1 ≤ p
  hk : 1 ≤ k
  hn : 1 ≤ n
  ha : ∀ i, a i ≠ 0
  h : IsAdaptive p k a w
  hκ : 1 ≤ κ
  hσ : 0 < σ
  up : ∀ x, ∑ j, ⟪a j, x⟫ ^ 2 ≤ (κ * σ) ^ 2 * ‖x‖ ^ 2
  low : ∀ i : Fin n, ∀ x ∈ Submodule.span ℝ (a '' {j | j ≤ i}),
      σ ^ 2 * ‖x‖ ^ 2 ≤ ∑ j ∈ univ.filter (· ≤ i), ⟪a j, x⟫ ^ 2

/-- Gram matrix of the first `m` rows. -/
noncomputable def Gm (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (m : ℕ) : Mat d :=
  gram (pre (coef p w) m) a

theorem mem_span_of_orth (V : Subspace d) {x : Vec d}
    (h : ∀ z, (∀ v ∈ V, ⟪v, z⟫ = 0) → ⟪x, z⟫ = 0) : x ∈ V := by
  have hz : ∀ v ∈ V, ⟪v, x - V.starProjection x⟫ = 0 := fun v hv =>
    Submodule.inner_right_of_mem_orthogonal hv (Submodule.sub_starProjection_mem_orthogonal x)
  have h1 := h _ hz
  have h2 := hz _ (V.starProjection_apply_mem x)
  have h3 : ⟪x - V.starProjection x, x - V.starProjection x⟫ = 0 := by
    rw [inner_sub_left, h1, h2, sub_zero]
  rw [inner_self_eq_zero, sub_eq_zero] at h3
  rw [h3]; exact V.starProjection_apply_mem x

theorem quad_Gm (p : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (m : ℕ) (x : Vec d) :
    quad (Gm p a w m) x = ∑ i, if i.val < m then w i ^ theta p * ⟪a i, x⟫ ^ 2 else 0 := by
  rw [Gm, quad_gram]
  refine sum_congr rfl fun i _ => ?_
  unfold pre coef; split_ifs <;> simp

theorem pmass_add (w : Fin n → ℝ) {m : ℕ} (hm : m ≤ n) :
    mass w = pmass w 0 m + pmass w m n := by
  rw [mass, pmass, pmass, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := i.isLt
  by_cases h : i.val < m
  · rw [ite_eq_left ⟨Nat.zero_le _, h⟩, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, this⟩, zero_add]

namespace Hyp
variable {p : ℝ} {k : ℕ} {a : Fin n → Vec d} {w : Fin n → ℝ} {σ κ : ℝ} (H : Hyp p k a w σ κ)
include H

theorem hc : ∀ i, 0 ≤ coef p w i := coef_nonneg p H.h.pos
theorem hpc (m : ℕ) : ∀ i, 0 ≤ pre (coef p w) m i := pre_nonneg H.hc m
theorem w1 (i : Fin n) : w i ≤ 1 := weight_le_one H.hp H.ha H.h i
theorem npos : (0 : ℝ) < n := by exact_mod_cast H.hn
theorem kpos : (1 : ℝ) ≤ k := by exact_mod_cast H.hk
theorem Bpos : 0 < (κ * σ) ^ 2 := by have := H.hσ; have := H.hκ; positivity

theorem mono {m m' : ℕ} (h : m ≤ m') : R p k a w m ≤ R p k a w m' := R_mono H.hk H.h.pos h

theorem row_le {m : ℕ} (i : Fin n) (hi : i.val < m) (x : Vec d) :
    ⟪a i, x⟫ ^ 2 ≤ w i ^ (2 / p) * (quad (Gm p a w m) x + R p k a w m * ‖x‖ ^ 2) := by
  obtain ⟨hP, ⟨y, hy⟩, hq⟩ := sol_step H.hp H.ha H.h i
  have h1 := hP.sq_inner_le hy x
  rw [hq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (quad_step_le (p := p) (a := a) H.hk H.h.pos i hi le_rfl x) (rpow_nonneg (H.h.pos i).le _))

theorem N_nonneg (m : ℕ) (x : Vec d) :
    0 ≤ quad (Gm p a w m) x + R p k a w m * ‖x‖ ^ 2 :=
  add_nonneg (quad_gram_nonneg (H.hpc m) a x) (mul_nonneg (R_nonneg k m) (sq_nonneg _))

theorem inner_le (i : Fin n) (x : Vec d) : ⟪a i, x⟫ ^ 2 ≤ (κ * σ) ^ 2 * ‖x‖ ^ 2 :=
  (single_le_sum (f := fun j => ⟪a j, x⟫ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans
    (H.up x)

theorem norm_le (i : Fin n) : ‖a i‖ ^ 2 ≤ (κ * σ) ^ 2 := by
  have h := H.inner_le i (a i)
  rw [real_inner_self_eq_norm_sq] at h
  have : 0 < ‖a i‖ ^ 2 := pow_pos (norm_pos_iff.2 (H.ha i)) 2
  exact le_of_mul_le_mul_right (by rw [← sq]; exact h) this

theorem gram_upper (m : ℕ) (x : Vec d) :
    quad (Gm p a w m) x ≤ (R p k a w m + 4 * n ^ 2 * (κ * σ) ^ 2) * ‖x‖ ^ 2 := by
  have hn := H.npos
  set g := quad (Gm p a w m) x with hg
  set N := g + R p k a w m * ‖x‖ ^ 2 with hN
  set T := (κ * σ) ^ 2 * ‖x‖ ^ 2 with hT
  have hN0 : 0 ≤ N := H.N_nonneg m x
  have hT0 : 0 ≤ T := by positivity
  have hsum : g ≤ ∑ _i : Fin n, (N / (2 * n) + 2 * n * T) := by
    rw [hg, quad_Gm]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact term_le H.hp (H.h.pos i) (H.w1 i) (by positivity) (sq_nonneg _) hN0
        (H.row_le i hi x) (H.inner_le i x)
    · positivity
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (n : ℝ) * (N / (2 * n) + 2 * n * T) = N / 2 + 2 * n ^ 2 * T := by
    field_simp
  rw [e, hN, hT] at hsum
  linarith

theorem rho_upper : R p k a w n ≤ n ^ 2 * (κ * σ) ^ 2 := by
  have hn := H.npos
  have hB := H.Bpos
  have hk := H.kpos
  rcases (R_nonneg (p := p) (a := a) (w := w) k n).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  set r := R p k a w n with hr
  have hdeff : deff (gram (pre (coef p w) n) a) r = 3 * k :=
    (deff_arho_eq H.hk (H.hpc n) a h0).1
  rw [deff_pos _ _ h0, pre_full] at hdeff
  have hA := isRidge_gram H.hc a h0
  have hsum : ∑ i, coef p w i * invQuad (shift (gram (coef p w) a) r) (a i) ≤
      ∑ _i : Fin n, (1 / n + n * ((κ * σ) ^ 2 / r)) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨hP, ⟨y, hy⟩, hq⟩ := sol_step H.hp H.ha H.h i
    set v := invQuad (shift (gram (coef p w) a) r) (a i) with hv
    set y' := app (shift (gram (coef p w) a) r)⁻¹ (a i)
    have hy' : app (shift (gram (coef p w) a) r) y' = a i := hA.app_inv _
    have hv1 : v = 2 * ⟪a i, y'⟫ - quad (shift (gram (coef p w) a) r) y' :=
      (var_self hy').symm
    have h1 := hP.le_pinv hy y'
    rw [hq] at h1
    have h2 := quad_step_le (p := p) (a := a) H.hk H.h.pos i i.isLt (r := r) le_rfl y'
    rw [pre_full, ← quad_shift] at h2
    have hvN : v ≤ w i ^ (2 / p) * 1 := by linarith
    have hvT : v ≤ (κ * σ) ^ 2 / r := by
      rw [le_div_iff₀ h0, mul_comm]
      exact (hA.invQuad_le (a i)).trans (H.norm_le i)
    exact term_le H.hp (H.h.pos i) (H.w1 i) hn (hA.invQuad_nonneg _) zero_le_one hvN hvT
  rw [hdeff, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (n : ℝ) * (1 / n + n * ((κ * σ) ^ 2 / r)) = 1 + n ^ 2 * (κ * σ) ^ 2 / r := by
    field_simp
  rw [e] at hsum
  have : 1 ≤ n ^ 2 * (κ * σ) ^ 2 / r := by linarith
  rwa [one_le_div h0] at this

/-! ### Initial phase -/

theorem gram_lower {m : ℕ} (hm : m ≤ n) (hR : ∀ j < m, R p k a w j = 0)
    (x : Vec d) (hx : InR (pre (coef p w) m) a x) :
    σ ^ 2 / n * ‖x‖ ^ 2 ≤ quad (Gm p a w m) x := by
  have hn := H.npos
  have hg0 : 0 ≤ quad (Gm p a w m) x := quad_gram_nonneg (H.hpc m) a x
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have : ⟪x, x⟫ = 0 := hx x fun i hi => by simp [pre] at hi
    rw [real_inner_self_eq_norm_sq] at this
    rw [this, mul_zero]; exact hg0
  let i : Fin n := ⟨m - 1, by omega⟩
  have hi : ∀ j : Fin n, j ≤ i ↔ j.val < m := fun j => by
    rw [Fin.le_iff_val_le_val]; change j.val ≤ m - 1 ↔ _; omega
  have hmem : x ∈ Submodule.span ℝ (a '' {j | j ≤ i}) := by
    refine mem_span_of_orth _ fun z hz => hx z fun j hj => hz _ ?_
    refine Submodule.subset_span ⟨j, (hi j).2 ?_, rfl⟩
    by_contra hcon
    simp [pre, hcon] at hj
  have h1 := H.low i x hmem
  have h2 : ∑ j ∈ univ.filter (· ≤ i), ⟪a j, x⟫ ^ 2 ≤ ∑ _j : Fin n, quad (Gm p a w m) x := by
    refine (sum_le_sum fun j hj => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hg0)
    have hjm : j.val < m := (hi j).1 (mem_filter.1 hj).2
    have hRj : R p k a w j = 0 := hR j hjm
    obtain ⟨hP, ⟨y, hy⟩, hq⟩ := sol_step H.hp H.ha H.h j
    have h3 := hP.sq_inner_le hy x
    rw [hq, quad_shift, hRj, zero_mul, add_zero] at h3
    have h4 : quad (gram (pre (coef p w) (j.val + 1)) a) x ≤ quad (Gm p a w m) x :=
      quad_gram_mono (pre_mono H.hc (show j.val + 1 ≤ m from hjm)) a x
    have h5 := mul_le_mul (q_le_one H.hp (H.h.pos j) (H.w1 j)) h4
      (quad_gram_nonneg (H.hpc _) a x) zero_le_one
    linarith
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith

theorem Lpos : 0 < σ ^ 2 / n := by have := H.hσ; have := H.npos; positivity

theorem init_mass {m₀ : ℕ} (hm₀ : m₀ ≤ n) (hR : ∀ j < m₀, R p k a w j = 0) :
    ∀ m ≤ m₀, pmass w 0 m ≤
      2 * psi (pre (coef p w) m) a (σ ^ 2 / n) + (Gm p a w m).rank := by
  have hL := H.Lpos
  intro m
  induction m with
  | zero =>
    intro _
    rw [pmass_self]
    have := psi_nonneg (H.hpc 0) a hL
    positivity
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    let i : Fin n := ⟨m, by omega⟩
    have hRi : R p k a w i = 0 := hR m (by omega)
    have hpm : pmass w 0 (m + 1) = pmass w 0 m + w i := pmass_succ w i (Nat.zero_le _)
    have hst := psi_step_ge H.hc a i hL
    change coef p w i * invQuad (shift (gram (pre (coef p w) (m + 1)) a) (σ ^ 2 / n)) (a i) ≤
      psi (pre (coef p w) (m + 1)) a (σ ^ 2 / n) - psi (pre (coef p w) m) a (σ ^ 2 / n) at hst
    have hci : 0 < coef p w i := rpow_pos_of_pos (H.h.pos i) _
    rw [hpm]
    by_cases hin : InR (pre (coef p w) m) a (a i)
    · have hrk : (Gm p a w (m + 1)).rank = (Gm p a w m).rank := rank_succ_in H.hc i hin
      obtain ⟨_, _, hq⟩ := sol_step H.hp H.ha H.h i
      change pinvQuad (shift (gram (pre (coef p w) (m + 1)) a) (R p k a w i)) (a i) = _ at hq
      rw [hRi, shift_zero] at hq
      have hcmp := invQuad_ge_half (H.hpc (m + 1)) hL
        (H.gram_lower (m := m + 1) (by omega) (fun j hj => hR j (by omega)))
        (inR_mono (pre_mono H.hc (show m ≤ m + 1 by omega)) hin)
      rw [hq] at hcmp
      have := mul_le_mul_of_nonneg_left hcmp hci.le
      have e : coef p w i * w i ^ (2 / p) = w i := coef_mul (H.h.pos i)
      rw [hrk]; linarith
    · have hrk : (Gm p a w m).rank + 1 ≤ (Gm p a w (m + 1)).rank :=
        rank_succ_out H.hc i hci hin
      have hrk' : ((Gm p a w m).rank : ℝ) + 1 ≤ (Gm p a w (m + 1)).rank := by
        exact_mod_cast hrk
      have := mul_nonneg hci.le ((isRidge_gram (H.hpc (m + 1)) a hL).invQuad_nonneg (a i))
      linarith [H.w1 i]

theorem exists_cut : ∃ m₀ ≤ n, (∀ j < m₀, R p k a w j = 0) ∧ (m₀ < n → 0 < R p k a w m₀) := by
  classical
  have hex : ∃ m, n ≤ m ∨ 0 < R p k a w m := ⟨n, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun j hj => ?_, fun hlt => ?_⟩
  · have := Nat.find_min hex hj
    exact le_antisymm (not_lt.1 fun h => this (Or.inr h)) (R_nonneg k j)
  · exact (Nat.find_spec hex).resolve_left (by omega)

theorem cut_rank {m₀ : ℕ} (hm₀ : m₀ ≤ n) (hR : ∀ j < m₀, R p k a w j = 0) :
    ((Gm p a w m₀).rank : ℝ) ≤ 3 * k + 1 := by
  rcases m₀ with _ | m
  · rw [Gm, rank_pre_zero, Nat.cast_zero]; positivity
  · have h1 := rank_le_of_arho H.hk (H.hpc m) a (hR m (by omega))
    have h2 : (Gm p a w (m + 1)).rank ≤ (gram (pre (coef p w) m) a).rank + 1 :=
      rank_succ_le a ⟨m, by omega⟩
    have h3 : ((Gm p a w (m + 1)).rank : ℝ) ≤ (gram (pre (coef p w) m) a).rank + 1 := by
      exact_mod_cast h2
    linarith

theorem upper_all (m : ℕ) (hm : m ≤ n) (x : Vec d) :
    quad (gram (pre (coef p w) m) a) x ≤ 5 * n ^ 2 * (κ * σ) ^ 2 * ‖x‖ ^ 2 := by
  have h1 := H.gram_upper m x
  have h2 := (H.mono hm).trans H.rho_upper
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x‖)
  change quad (gram (pre (coef p w) m) a) x ≤ _ at h1
  linarith

theorem Λ_ge : (1 / 2 : ℝ) ≤ log (2 * n * κ) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.hn
  have : (2 : ℝ) ≤ 2 * n * κ := by nlinarith [H.hκ]
  have := log_le_log two_pos this
  linarith [log_two_gt_d9]

/-- Any ratio between `σ²/n²` and the upper bound is polylogarithmic. -/
theorem log_ratio_le {y r : ℝ} (hy : 0 ≤ y) (hyU : y ≤ 5 * n ^ 2 * (κ * σ) ^ 2)
    (hr : σ ^ 2 / n ^ 2 ≤ r) : log (1 + y / r) ≤ 8 * log (2 * n * κ) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hσ := H.hσ
  have hκ := H.hκ
  have hlow : 0 < σ ^ 2 / n ^ 2 := by positivity
  have hr0 : 0 < r := hlow.trans_le hr
  have h1 : y / r ≤ 5 * n ^ 4 * κ ^ 2 := by
    rw [div_le_iff₀ hr0]
    have h2 := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 5 * n ^ 4 * κ ^ 2 by positivity)
    have e : 5 * (n : ℝ) ^ 4 * κ ^ 2 * (σ ^ 2 / n ^ 2) = 5 * n ^ 2 * (κ * σ) ^ 2 := by
      field_simp
    linarith
  have hX : (2 : ℝ) ≤ 2 * n * κ := by nlinarith
  have h3 : 1 + y / r ≤ (2 * n * κ) ^ 8 := by
    have a1 : (1 : ℝ) ≤ n ^ 4 * κ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn)
      (one_le_pow₀ hκ)
    have a2 : (n : ℝ) ^ 4 * κ ^ 2 ≤ (n * κ) ^ 8 := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ hn (by norm_num)) (pow_le_pow_right₀ hκ (by norm_num))
        (by positivity) (by positivity)
    rw [mul_assoc, mul_pow]
    linarith
  have h4 := log_le_log (by positivity) h3
  rw [log_pow] at h4
  exact_mod_cast h4

theorem init_bound {m₀ : ℕ} (hm₀ : m₀ ≤ n) (hR : ∀ j < m₀, R p k a w j = 0) :
    pmass w 0 m₀ ≤ 100 * k * log (2 * n * κ) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hL := H.Lpos
  have h1 := H.init_mass hm₀ hR m₀ le_rfl
  have hrk := H.cut_rank hm₀ hR
  have h2 := psi_le_rank (H.hpc m₀) a hL (H.upper_all m₀ hm₀)
  have hU0 : 0 ≤ 5 * (n : ℝ) ^ 2 * (κ * σ) ^ 2 := by positivity
  have h3 := H.log_ratio_le hU0 le_rfl (r := σ ^ 2 / n)
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith))
  have hΛ := H.Λ_ge
  have hk := H.kpos
  change _ ≤ ((Gm p a w m₀).rank : ℝ) * _ at h2
  have h4 : ((Gm p a w m₀).rank : ℝ) * log (1 + 5 * n ^ 2 * (κ * σ) ^ 2 / (σ ^ 2 / n)) ≤
      4 * k * (8 * log (2 * n * κ)) :=
    mul_le_mul (by linarith) h3 (log_nonneg (by
      have : 0 ≤ 5 * (n : ℝ) ^ 2 * (κ * σ) ^ 2 / (σ ^ 2 / n) := by positivity
      linarith)) (by positivity)
  nlinarith

theorem later_bound {m₀ : ℕ} (hm₀ : m₀ ≤ n) (hR : ∀ j < m₀, R p k a w j = 0)
    (h0 : 0 < R p k a w m₀) : pmass w m₀ n ≤ 200 * k * log (2 * n * κ) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.hn
  have hL := H.Lpos
  have hΛ := H.Λ_ge
  have hk := H.kpos
  set r := R p k a w m₀ with hr
  set r' := R p k a w n with hr'
  have hrr : r ≤ r' := H.mono hm₀
  have hr'0 : 0 < r' := h0.trans_le hrr
  have h1 : pmass w m₀ n ≤ psi (pre (coef p w) n) a r' - psi (pre (coef p w) m₀) a r +
      (3 * k + 1) * log (r' / r) := later' H.hp H.hk H.ha H.h m₀ hm₀ h0
  have h2 := psi_nonneg (H.hpc m₀) a h0
  -- lower bound on r
  have hlow1 : σ ^ 2 / n ≤ 3 * k * r :=
    arho_lower H.hk (H.hpc m₀) a h0 hL (H.gram_lower hm₀ hR)
  have hkn : 3 * (k : ℝ) ≤ n := by
    have := (deff_arho_eq H.hk (H.hpc m₀) a h0).2
    have : ((gram (pre (coef p w) m₀) a).rank : ℝ) ≤ n := by
      exact_mod_cast (rank_pre_le (coef p w) a m₀ hm₀).trans hm₀
    linarith
  have hlow : σ ^ 2 / n ^ 2 ≤ r := by
    rw [show σ ^ 2 / (n : ℝ) ^ 2 = σ ^ 2 / n / n by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hU0 : 0 ≤ 5 * (n : ℝ) ^ 2 * (κ * σ) ^ 2 := by positivity
  have h3 := psi_le_deff (H.hpc n) a hr'0 hU0 (H.upper_all n le_rfl)
  have hdeff : deff (gram (pre (coef p w) n) a) r' = 3 * k :=
    (deff_arho_eq H.hk (H.hpc n) a hr'0).1
  rw [hdeff] at h3
  have h4 := H.log_ratio_le hU0 le_rfl (hlow.trans hrr)
  have hup : r' ≤ n ^ 2 * (κ * σ) ^ 2 := H.rho_upper
  have h5 := H.log_ratio_le hr'0.le (by nlinarith) hlow
  have h6 : log (r' / r) ≤ log (1 + r' / r) := log_le_log (by positivity) (by linarith)
  have h7 : 0 ≤ log (r' / r) := log_nonneg ((one_le_div h0).2 hrr)
  have h8 : (3 * (k : ℝ) + 1) * log (r' / r) ≤ 4 * k * (8 * log (2 * n * κ)) :=
    mul_le_mul (by linarith) (h6.trans h5) h7 (by positivity)
  have h9 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 6 * k by positivity)
  nlinarith

theorem total : mass w ≤ 300 * k * log (2 * n * κ) := by
  obtain ⟨m₀, hm₀, hR, hpos⟩ := H.exists_cut
  rw [pmass_add w hm₀]
  have h1 := H.init_bound hm₀ hR
  have h2 : pmass w m₀ n ≤ 200 * k * log (2 * n * κ) := by
    rcases hm₀.eq_or_lt with e | e
    · subst e; rw [pmass_self]
      have := H.Λ_ge
      have : 0 ≤ log (2 * m₀ * κ) := by linarith
      positivity
    · exact H.later_bound hm₀ hR (hpos e)
  linarith

end Hyp

theorem mass' :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {p κ : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      1 ≤ p → 1 ≤ k → 1 ≤ n → (∀ i, a i ≠ 0) → IsAdaptive p k a w → 1 ≤ κ → OnlineCond a κ →
      mass w ≤ C * k * log (2 * n * κ) := by
  refine ⟨300, by norm_num, ?_⟩
  intro n d k p κ a w hp hk hn ha h hκ ⟨σ, hσ, up, low⟩
  exact Hyp.total ⟨hp, hk, hn, ha, h, hκ, hσ, up, low⟩

end RidgeLewis.AdaptAux
