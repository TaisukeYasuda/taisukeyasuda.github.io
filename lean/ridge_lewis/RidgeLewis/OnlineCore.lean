import RidgeLewis.OnlineAux

/-! # Helpers for `Online.lean`: the scalar equation and prefix Gram matrices -/

namespace RidgeLewis.OnlineAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

theorem p_pos (hs : Setting p lam a) : 0 < p := lt_of_lt_of_le one_pos hs.one_le

theorem theta_mul {t : ℝ} (ht : 0 < t) (p : ℝ) : t ^ theta p * t ^ (2 / p) = t := by
  rw [← rpow_add ht, theta, sub_add_cancel, rpow_one]

theorem back {t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) : (t ^ (p / 2)) ^ (2 / p) = t := by
  rw [← rpow_mul ht, show p / 2 * (2 / p) = 1 by field_simp, rpow_one]

theorem fwd {t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) : (t ^ (2 / p)) ^ (p / 2) = t := by
  rw [← rpow_mul ht, show 2 / p * (p / 2) = 1 by field_simp, rpow_one]

/-- The scalar form of one online step. -/
def Step (p Q t : ℝ) : Prop := 0 < t ∧ t = (Q / (1 + t ^ theta p * Q)) ^ (p / 2)

theorem step_iff {Q t : ℝ} (hp : 0 < p) (hQ : 0 < Q) (ht : 0 < t) :
    t = (Q / (1 + t ^ theta p * Q)) ^ (p / 2) ↔ t ^ (2 / p) + t * Q = Q := by
  have hc : 0 < t ^ theta p := rpow_pos_of_pos ht _
  have hD : 0 < 1 + t ^ theta p * Q := by positivity
  have hr : 0 ≤ Q / (1 + t ^ theta p * Q) := by positivity
  have hm := theta_mul ht p
  constructor
  · intro h
    have h1 : t ^ (2 / p) = Q / (1 + t ^ theta p * Q) := by
      conv_lhs => rw [h]
      exact back hp hr
    rw [eq_div_iff hD.ne'] at h1
    linear_combination h1 - Q * hm
  · intro h
    have h1 : Q / (1 + t ^ theta p * Q) = t ^ (2 / p) := by
      rw [div_eq_iff hD.ne']
      linear_combination -h - Q * hm
    rw [h1, fwd hp ht.le]

theorem Step.eq {Q t : ℝ} (hp : 0 < p) (hQ : 0 < Q) (h : Step p Q t) :
    t ^ (2 / p) + t * Q = Q := (step_iff hp hQ h.1).mp h.2

theorem Step.lt_one {Q t : ℝ} (hp : 0 < p) (hQ : 0 < Q) (h : Step p Q t) : t < 1 := by
  have h1 := h.eq hp hQ
  have h2 := rpow_pos_of_pos h.1 (2 / p)
  by_contra hc
  have : 1 ≤ t := not_lt.mp hc
  nlinarith

theorem Step.unique {Q t t' : ℝ} (hp : 0 < p) (hQ : 0 < Q) (h : Step p Q t)
    (h' : Step p Q t') : t = t' := by
  have e := h.eq hp hQ
  have e' := h'.eq hp hQ
  have hz : 0 < 2 / p := by positivity
  rcases lt_trichotomy t t' with hl | hl | hl
  · have := rpow_lt_rpow h.1.le hl hz
    nlinarith
  · exact hl
  · have := rpow_lt_rpow h'.1.le hl hz
    nlinarith

theorem exists_step {Q : ℝ} (hp : 0 < p) (hQ : 0 < Q) : ∃ t, Step p Q t := by
  have hz : 0 < 2 / p := by positivity
  let f : ℝ → ℝ := fun t => t ^ (2 / p) + t * Q
  have hf : Continuous f :=
    (Real.continuous_rpow_const hz.le).add (continuous_id.mul continuous_const)
  have h0 : f 0 = 0 := by simp [f, zero_rpow hz.ne']
  have h1 : f 1 = 1 + Q := by simp [f]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show Q ∈ Set.Icc (f 0) (f 1) by rw [h0, h1]; constructor <;> linarith)
  have htpos : 0 < t := by
    rcases ht.1.eq_or_lt with he | he
    · rw [← he, h0] at hft; linarith
    · exact he
  exact ⟨t, htpos, (step_iff hp hQ htpos).mpr hft⟩

/-! ### Prefix matrices -/

/-- `G_{<i} + ρ I`. -/
noncomputable def bef (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) : Mat d :=
  shift (gramBefore p a w i) (rho p lam)

/-- `M_i`. -/
noncomputable def aft (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) : Mat d :=
  shift (gramBefore p a w i + outer (w i ^ theta p) (a i)) (rho p lam)

theorem ridge_bef (hs : Setting p lam a) (hw : ∀ i, 0 < w i) (i : Fin n) :
    IsRidge (rho p lam) (bef p lam a w i) := by
  refine isRidge_gram (fun j => ?_) a (rho_pos hs.lam_pos)
  split_ifs
  · exact (rpow_pos_of_pos (hw j) _).le
  · exact le_rfl

theorem ridge_M (hs : Setting p lam a) (hw : ∀ i, 0 < w i) :
    IsRidge (rho p lam) (M p lam a w) :=
  isRidge_gram (fun j => (rpow_pos_of_pos (hw j) _).le) a (rho_pos hs.lam_pos)

theorem aft_eq (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) :
    aft p lam a w i = bef p lam a w i + outer (w i ^ theta p) (a i) := by
  unfold aft bef shift; abel

theorem step_of (h : IsOnline p lam a w) (hs : Setting p lam a) (i : Fin n) :
    Step p (invQuad (bef p lam a w i) (a i)) (w i) := by
  refine ⟨h.pos i, ?_⟩
  rw [← sherman_morrison (ridge_bef hs h.pos i) (rpow_pos_of_pos (h.pos i) _).le, ← aft_eq]
  exact h.fixed i

theorem of_step (hs : Setting p lam a) (hw : ∀ i, 0 < w i) (i : Fin n)
    (h : Step p (invQuad (bef p lam a w i) (a i)) (w i)) :
    w i = invQuad (aft p lam a w i) (a i) ^ (p / 2) := by
  rw [aft_eq, sherman_morrison (ridge_bef hs hw i) (rpow_pos_of_pos (hw i) _).le]
  exact h.2

theorem bef_congr {w' : Fin n → ℝ} (i : Fin n) (h : ∀ j, j < i → w j = w' j) :
    bef p lam a w i = bef p lam a w' i := by
  unfold bef gramBefore
  congr 2
  funext j
  split_ifs with hj
  · rw [h j hj]
  · rfl

theorem exists_prefix (hs : Setting p lam a) (m : ℕ) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧
      ∀ i : Fin n, (i : ℕ) < m → Step p (invQuad (bef p lam a w i) (a i)) (w i) := by
  induction m with
  | zero => exact ⟨fun _ => 1, fun _ => one_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨w, hw, hst⟩ := ih
    by_cases hm : m < n
    · let i : Fin n := ⟨m, hm⟩
      obtain ⟨t, ht⟩ := exists_step (p_pos hs)
        ((ridge_bef hs hw i).invQuad_pos (hs.ne_zero i))
      refine ⟨Function.update w i t, fun j => ?_, fun j hj => ?_⟩
      · by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact ht.1
        · rw [Function.update_of_ne hji]; exact hw j
      · have hle : (j : ℕ) ≤ i := Nat.lt_succ_iff.mp hj
        rw [bef_congr (w' := w) j (fun l hl =>
          Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hl hle)) _ _)]
        by_cases hji : j = i
        · subst hji; rw [Function.update_self]; exact ht
        · rw [Function.update_of_ne hji]
          exact hst j (lt_of_le_of_ne hle (fun e => hji (Fin.ext e)))
    · exact ⟨w, hw, fun i _ => hst i (lt_of_lt_of_le i.2 (not_lt.mp hm))⟩

theorem online_unique (hs : Setting p lam a) {w' : Fin n → ℝ} (h : IsOnline p lam a w)
    (h' : IsOnline p lam a w') : w = w' := by
  have key : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) < m → w i = w' i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have s := step_of h hs i
      rw [bef_congr (w' := w') i (fun j hj => ih j (lt_of_lt_of_le hj (Nat.lt_succ_iff.mp hi)))] at s
      exact s.unique (p_pos hs) ((ridge_bef hs h'.pos i).invQuad_pos (hs.ne_zero i))
        (step_of h' hs i)
  funext i
  exact key n i i.2

/-! ### Prefixes indexed by naturals -/

noncomputable def pre (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (m : ℕ) : Mat d :=
  shift (gram (fun j => if (j : ℕ) < m then w j ^ theta p else 0) a) (rho p lam)

theorem ridge_pre (hs : Setting p lam a) (hw : ∀ i, 0 < w i) (m : ℕ) :
    IsRidge (rho p lam) (pre p lam a w m) := by
  refine isRidge_gram (fun j => ?_) a (rho_pos hs.lam_pos)
  split_ifs
  · exact (rpow_pos_of_pos (hw j) _).le
  · exact le_rfl

theorem aft_eq_pre (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) :
    aft p lam a w i = pre p lam a w (i + 1) := by
  unfold aft pre gramBefore gram
  congr 1
  have : ∀ j : Fin n, outer (if (j : ℕ) < i + 1 then w j ^ theta p else 0) (a j) =
      outer (if j < i then w j ^ theta p else 0) (a j) +
        if j = i then outer (w i ^ theta p) (a i) else 0 := by
    intro j
    rcases lt_trichotomy j i with h | h | h
    · have h' : (j : ℕ) < i + 1 := Nat.lt_succ_of_lt h
      simp [h, h', h.ne]
    · subst h; simp [outer]
    · have h' : ¬ (j : ℕ) < i + 1 := by
        have : (i : ℕ) < j := h; omega
      simp [h', not_lt.mpr h.le, h.ne']
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
  simp

theorem upd_pre (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) :
    Upd (pre p lam a w i) (pre p lam a w (i + 1)) (w i ^ theta p) (a i) := by
  intro x
  rw [← aft_eq_pre, aft_eq, app_add, app_outer]
  rfl

theorem quad_pre_zero (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) (x : Vec d) :
    quad (pre p lam a w 0) x = rho p lam * ‖x‖ ^ 2 := by
  simp [pre, quad_shift, quad_gram]

theorem pre_n (p lam : ℝ) (a : Fin n → Vec d) (w : Fin n → ℝ) :
    pre p lam a w n = M p lam a w := by
  simp [pre, M, G]

theorem telescope (f : ℕ → ℝ) (n : ℕ) : ∑ i : Fin n, (f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

theorem aft_le_M (hw : ∀ i, 0 < w i) (i : Fin n) (x : Vec d) :
    quad (aft p lam a w i) x ≤ 1 * quad (M p lam a w) x := by
  rw [one_mul, aft_eq_pre, quad_M, pre, quad_shift, quad_gram]
  gcongr with j
  split_ifs
  · exact le_rfl
  · exact (rpow_pos_of_pos (hw j) _).le

theorem inv_aft (hs : Setting p lam a) (h : IsOnline p lam a w) (i : Fin n) :
    invQuad (aft p lam a w i) (a i) = w i ^ (2 / p) := by
  have hA : IsRidge (rho p lam) (aft p lam a w i) := by
    rw [aft_eq_pre]; exact ridge_pre hs h.pos _
  conv_rhs => rw [h.fixed i]
  exact (back (p_pos hs) (hA.invQuad_nonneg _)).symm

end RidgeLewis.OnlineAux
