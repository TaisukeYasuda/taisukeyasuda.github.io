import RidgeLewis.AdaptAux

namespace RidgeLewis.AdaptAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

theorem S_eq_deff (hlam : 0 < lam) (a : Fin n → Vec d) (w : Fin n → ℝ) :
    S p lam a w = deff (gram (coef p w) a) (rho p lam) := by
  rw [deff_pos _ _ (rho_pos hlam)]; rfl

theorem cert_le_two' (hs : Setting p lam a) (hp : p ≤ 2) (h : IsOneSided p lam 1 a w) {k : ℕ}
    (hS : 3 * (k : ℝ) ≤ S p lam a w) : lam * k ≤ opt p a k := by
  obtain ⟨ws, hws⟩ := exists_rlw hs
  have hdom := dom_gram hs hp h hws
  have h1 : S p lam a w ≤ S p lam a ws := by
    rw [S_eq_deff hs.lam_pos, S_eq_deff hs.lam_pos]
    exact deff_mono (coef_nonneg p h.pos) (coef_nonneg p hws.pos) a hdom (rho_pos hs.lam_pos).le
  have h2 : S p lam a ws = mass ws := sum_congr rfl fun i _ => hws.tau_eq hs i
  have h3 := mass_bound_opt hs hws k
  have h4 : bp p = 1 := max_eq_left (by linarith)
  rw [h4] at h3
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h5 : (k : ℝ) ≤ opt p a k / lam := by linarith
  rw [le_div_iff₀ hs.lam_pos] at h5
  linarith

theorem cert_gt_two' (hs : Setting p lam a) (hp : 2 < p) (hw : ∀ i, 0 < w i) {k : ℕ}
    (hS : 3 * (k : ℝ) ≤ S p lam a w) :
    lam * (2 * (k : ℝ)) ^ (p / 2) ≤ mass w ^ (p / 2 - 1) * opt p a k := by
  have hopt := opt_nonneg p a k
  have hW : 0 ≤ mass w := sum_nonneg fun i _ => (hw i).le
  have he : 0 < p / 2 := by linarith
  have he' : 0 < p / 2 - 1 := by linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [Nat.cast_zero, mul_zero, zero_rpow he.ne']
    exact mul_nonneg (rpow_nonneg hW _) hopt
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hWpos : 0 < mass w := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [S] at hS; linarith
    · exact sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, mem_univ _⟩
  have h := S_cert hs hp.le hw k
  rw [max_eq_left (by linarith), show 1 - p / 2 = -(p / 2 - 1) by ring, rpow_neg hW,
    ← div_eq_mul_inv, le_div_iff₀ hs.lam_pos, div_mul_eq_mul_div,
    div_le_iff₀ (rpow_pos_of_pos hWpos _)] at h
  have h2 : (2 * (k : ℝ)) ^ (p / 2) ≤ (S p lam a w - k) ^ (p / 2) :=
    rpow_le_rpow (by positivity) (by linarith) he.le
  have := mul_le_mul_of_nonneg_left h2 hs.lam_pos.le
  linarith

/-! ### The sequence -/

noncomputable def R (p : ℝ) (k : ℕ) (a : Fin n → Vec d) (w : Fin n → ℝ) (m : ℕ) : ℝ :=
  adaptiveRho k (gram (pre (coef p w) m) a)

def Step (p : ℝ) (k : ℕ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) (t : ℝ) : Prop :=
  IsStep p (pre (coef p w) i) a (R p k a w i) (a i) t

theorem step_of {k : ℕ} (h : IsAdaptive p k a w) (i : Fin n) : Step p k a w i (w i) :=
  ⟨h.pos i, h.fixed i⟩

theorem R_full (k : ℕ) : R p k a w n = adaptiveRho k (G p a w) := by
  rw [R, pre_full]; rfl

theorem R_nonneg (k : ℕ) (m : ℕ) : 0 ≤ R p k a w m := arho_nonneg _ _

theorem pc_nonneg (hw : ∀ i, 0 < w i) (m : ℕ) : ∀ i, 0 ≤ pre (coef p w) m i :=
  pre_nonneg (coef_nonneg p hw) m

theorem R_mono {k : ℕ} (hk : 1 ≤ k) (hw : ∀ i, 0 < w i) {m m' : ℕ} (h : m ≤ m') :
    R p k a w m ≤ R p k a w m' :=
  arho_mono hk (pc_nonneg hw m) (pc_nonneg hw m') a
    (quad_gram_mono (pre_mono (coef_nonneg p hw) h) a)

theorem pre_congr {c c' : Fin n → ℝ} {m : ℕ} (h : ∀ j : Fin n, j.val < m → c j = c' j) :
    pre c m = pre c' m := by
  funext j; unfold pre
  split_ifs with hj
  · exact h j hj
  · rfl

theorem step_congr {k : ℕ} {w' : Fin n → ℝ} {i : Fin n} (h : ∀ j : Fin n, j < i → w j = w' j) :
    Step p k a w i = Step p k a w' i := by
  have : pre (coef p w) i = pre (coef p w') i :=
    pre_congr fun j hj => by simp only [coef, h j hj]
  unfold Step R; rw [this]

theorem exists_adaptive' (hp : 1 ≤ p) {k : ℕ} (ha : ∀ i, a i ≠ 0) :
    ∃! w, IsAdaptive p k a w := by
  have hp0 : 0 < p := by linarith
  have build : ∀ m, m ≤ n → ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧
      ∀ i : Fin n, i.val < m → Step p k a w i (w i) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨fun _ => 1, fun _ => one_pos, fun i hi => absurd hi (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨w, hw, hst⟩ := ih (by omega)
      let i : Fin n := ⟨m, hm⟩
      obtain ⟨t, ht, _⟩ := step_unique_exists hp0 (pc_nonneg (p := p) hw i) a
        (R_nonneg (p := p) (a := a) (w := w) k i) (ha i)
      have hagree : ∀ j : Fin n, j.val < m → Function.update w i t j = w j := by
        intro j hj
        exact Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hj) _ _
      refine ⟨Function.update w i t, fun j => ?_, fun j hj => ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact ht.1
        · rw [Function.update_of_ne hj]; exact hw j
      · rw [step_congr (w' := w) fun l hl => hagree l (by
          have : l.val < j.val := hl; omega)]
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact ht
        · have hne : j.val ≠ m := fun h => hji (Fin.ext h)
          have hlt : j.val < m := by omega
          rw [hagree j hlt]; exact hst j hlt
  obtain ⟨w, hw, hst⟩ := build n le_rfl
  refine ⟨w, ⟨hw, fun i => (hst i i.isLt).2⟩, fun w' hw' => ?_⟩
  have key : ∀ m, ∀ i : Fin n, i.val < m → w' i = w i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi
      have h1 := step_of hw' i
      rw [step_congr (w' := w) fun l hl => ih l (by have : l.val < i.val := hl; omega)] at h1
      obtain ⟨t, _, hu⟩ := step_unique_exists hp0 (pc_nonneg (p := p) hw i) a
        (R_nonneg (p := p) (a := a) (w := w) k i) (ha i)
      rw [hu _ h1, hu _ (hst i i.isLt)]
  exact funext fun i => key n i i.isLt

theorem weight_le_one (hp : 1 ≤ p) {k : ℕ} (ha : ∀ i, a i ≠ 0) (h : IsAdaptive p k a w)
    (i : Fin n) : w i ≤ 1 :=
  IsStep.le_one (by linarith) (pc_nonneg h.pos i) (R_nonneg k i) (ha i) (step_of h i)

/-- The matrix used at step `i`. -/
theorem upd_eq (k : ℕ) (i : Fin n) :
    upd (pre (coef p w) i) a (w i ^ theta p) (a i) (R p k a w i) =
      shift (gram (pre (coef p w) (i.val + 1)) a) (R p k a w i) := by
  rw [gram_pre_succ]; rfl

theorem sol_step (hp : 1 ≤ p) {k : ℕ} (ha : ∀ i, a i ≠ 0) (h : IsAdaptive p k a w)
    (i : Fin n) :
    PSD (shift (gram (pre (coef p w) (i.val + 1)) a) (R p k a w i)) ∧
    (∃ x, app (shift (gram (pre (coef p w) (i.val + 1)) a) (R p k a w i)) x = a i) ∧
    pinvQuad (shift (gram (pre (coef p w) (i.val + 1)) a) (R p k a w i)) (a i) =
      w i ^ (2 / p) := by
  rw [← upd_eq]
  have hc := pc_nonneg (p := p) h.pos i
  have ht : 0 < w i ^ theta p := rpow_pos_of_pos (h.pos i) _
  exact ⟨psd_upd hc a ht.le _ (R_nonneg k i), exists_sol_upd hc a ht (R_nonneg k i) (ha i),
    IsStep.score (by linarith) hc (R_nonneg k i) (ha i) (step_of h i)⟩

theorem quad_step_le {k : ℕ} (hk : 1 ≤ k) (hw : ∀ i, 0 < w i) (i : Fin n) {m : ℕ}
    (hm : i.val < m) {r : ℝ} (hr : R p k a w m ≤ r) (x : Vec d) :
    quad (shift (gram (pre (coef p w) (i.val + 1)) a) (R p k a w i)) x ≤
      quad (gram (pre (coef p w) m) a) x + r * ‖x‖ ^ 2 := by
  rw [quad_shift]
  have h1 := quad_gram_mono (pre_mono (coef_nonneg p hw) (show i.val + 1 ≤ m from hm)) a x
  have h2 : R p k a w i ≤ r := (R_mono hk hw hm.le).trans hr
  have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x‖)
  linarith

theorem oneSided' (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (hlam : 0 < lam) (hl : adaptiveRho k (G p a w) ≤ rho p lam) :
    IsOneSided p lam 1 a w := by
  refine ⟨h.pos, fun i => ?_⟩
  obtain ⟨hP, ⟨x, hx⟩, hq⟩ := sol_step hp ha h i
  have hM : IsRidge (rho p lam) (M p lam a w) :=
    isRidge_gram (coef_nonneg p h.pos) a (rho_pos hlam)
  set y := app (M p lam a w)⁻¹ (a i)
  have hy : app (M p lam a w) y = a i := hM.app_inv _
  have h1 := hP.le_pinv hx y
  rw [hq] at h1
  have h2 := quad_step_le (p := p) (a := a) hk h.pos i i.isLt (r := rho p lam)
    (by rwa [R_full]) y
  rw [pre_full, ← quad_shift] at h2
  have h2' : quad (shift (gram (pre (coef p w) (i.val + 1)) a) (R p k a w i)) y ≤
      quad (M p lam a w) y := h2
  have h3 : q p lam a w i = 2 * ⟪a i, y⟫ - quad (M p lam a w) y := (var_self hy).symm
  have h4 : q p lam a w i ≤ w i ^ (2 / p) := by linarith
  rw [one_mul, tau]
  exact (mul_le_mul_of_nonneg_left h4 (rpow_nonneg (h.pos i).le _)).trans
    (coef_mul (p := p) (h.pos i)).le

theorem cert' (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (hρ : 0 < adaptiveRho k (G p a w)) :
    let lam := adaptiveRho k (G p a w) ^ (p / 2)
    (p ≤ 2 → lam * k ≤ opt p a k) ∧
    (2 < p → lam * (2 * (k : ℝ)) ^ (p / 2) ≤ mass w ^ (p / 2 - 1) * opt p a k) := by
  intro lam
  have hlam : 0 < lam := rpow_pos_of_pos hρ _
  have hr : rho p lam = adaptiveRho k (G p a w) := rpow_back' (by linarith) hρ.le
  have hs : Setting p lam a := ⟨hp, hlam, ha⟩
  have hS : 3 * (k : ℝ) ≤ S p lam a w := by
    rw [S_eq_deff hlam, hr]
    exact (deff_arho_eq hk (coef_nonneg p h.pos) a hρ).1.ge
  exact ⟨fun h2 => cert_le_two' hs h2 (oneSided' hp hk ha h hlam hr.ge) hS,
    fun h2 => cert_gt_two' hs h2 h.pos hS⟩

end RidgeLewis.AdaptAux
