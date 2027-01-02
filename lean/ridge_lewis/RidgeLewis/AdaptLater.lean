import RidgeLewis.AdaptSeq

namespace RidgeLewis.AdaptAux

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

/-- `Ψ = log det (I + G / r)`. -/
noncomputable def psi (c : Fin n → ℝ) (a : Fin n → Vec d) (r : ℝ) : ℝ :=
  log (shift (gram c a) r).det - d * log r

theorem psi_spec {c : Fin n → ℝ} (s : Spec c a) {r : ℝ} (hr : 0 < r) :
    psi c a r = ∑ j, log ((s.μ j + r) / r) := by
  have hpos : ∀ j, 0 < s.μ j + r := fun j => by linarith [s.nonneg j]
  rw [psi, s.det_shift, log_prod fun j _ => (hpos j).ne']
  have : (d : ℝ) * log r = ∑ _j : Fin d, log r := by simp
  rw [this, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => (log_div (hpos j).ne' hr.ne').symm

theorem psi_eq_det (c : Fin n → ℝ) (a : Fin n → Vec d) {r : ℝ} (hr : 0 < r)
    (hc : ∀ i, 0 ≤ c i) : log (shift (r⁻¹ • gram c a) 1).det = psi c a r := by
  obtain ⟨s⟩ := nonempty_spec hc a
  rw [psi_spec s hr, det_diag s.e _ (fun j => (s.μ j + r) / r), log_prod]
  · intro j _
    have := s.nonneg j
    positivity
  · intro j
    rw [app_shift, app_smul, s.eig, smul_smul, ← add_smul]
    congr 1; field_simp

theorem psi_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {r : ℝ}
    (hr : 0 < r) : 0 ≤ psi c a r := by
  obtain ⟨s⟩ := nonempty_spec hc a
  rw [psi_spec s hr]
  exact sum_nonneg fun j _ => log_nonneg ((one_le_div hr).2 (by linarith [s.nonneg j]))

theorem drop_scalar {μ r t : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hrt : r ≤ t) :
    log ((μ + r) / r) - log ((μ + t) / t) ≤ μ / (μ + r) * log (t / r) := by
  have ht : 0 < t := hr.trans_le hrt
  have h1 : 0 < μ + r := by linarith
  have h2 : 0 < μ + t := by linarith
  have hu : 0 < r / t := div_pos hr ht
  have key := geom_mean_le_arith_mean2_weighted (w₁ := μ / (μ + r)) (w₂ := r / (μ + r))
    (p₁ := r / t) (p₂ := 1) (by positivity) (by positivity) hu.le zero_le_one
    (by field_simp)
  rw [one_rpow, mul_one, mul_one] at key
  have e1 : μ / (μ + r) * (r / t) + r / (μ + r) = ((μ + t) / t) / ((μ + r) / r) := by
    field_simp
  rw [e1] at key
  have key2 := log_le_log (rpow_pos_of_pos hu _) key
  have a1 : 0 < (μ + t) / t := by positivity
  have a2 : 0 < (μ + r) / r := by positivity
  rw [log_rpow hu, log_div a1.ne' a2.ne'] at key2
  have e2 : log (r / t) = -log (t / r) := by
    rw [log_div hr.ne' ht.ne', log_div ht.ne' hr.ne']; ring
  rw [e2] at key2
  linarith

theorem psi_drop {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) :
    psi c a r - psi c a t ≤ deff (gram c a) r * log (t / r) := by
  obtain ⟨s⟩ := nonempty_spec hc a
  rw [psi_spec s hr, psi_spec s (hr.trans_le hrt), s.deff_eq_sum hr, ← sum_sub_distrib,
    sum_mul]
  exact sum_le_sum fun j _ => drop_scalar (s.nonneg j) hr hrt

theorem shift_add_outer (A : Mat d) (t : ℝ) (b : Vec d) (r : ℝ) :
    shift (A + outer t b) r = shift A r + outer t b := by
  unfold shift; abel

theorem psi_step {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) (i : Fin n) {r : ℝ}
    (hr : 0 < r) :
    psi (pre c (i.val + 1)) a r = psi (pre c i) a r +
      log (1 + c i * invQuad (shift (gram (pre c i) a) r) (a i)) := by
  have hA := isRidge_gram (pre_nonneg hc i) a hr
  have h0 : 0 ≤ c i * invQuad (shift (gram (pre c i) a) r) (a i) :=
    mul_nonneg (hc i) (hA.invQuad_nonneg _)
  rw [psi, psi, gram_pre_succ, shift_add_outer, det_add_outer hA,
    log_mul hA.det_pos.ne' (by positivity)]
  ring

/-- The increase of `Ψ` is at least the inclusive score. -/
theorem psi_step_ge {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    c i * invQuad (shift (gram (pre c (i.val + 1)) a) r) (a i) ≤
      psi (pre c (i.val + 1)) a r - psi (pre c i) a r := by
  have hA := isRidge_gram (pre_nonneg hc i) a hr
  rw [psi_step hc a i hr, gram_pre_succ, shift_add_outer, sherman_morrison hA (hc i)]
  have h0 : 0 ≤ c i * invQuad (shift (gram (pre c i) a) r) (a i) :=
    mul_nonneg (hc i) (hA.invQuad_nonneg _)
  have hpos : 0 < 1 + c i * invQuad (shift (gram (pre c i) a) r) (a i) := by linarith
  have := one_sub_inv_le_log_of_pos hpos
  have e : c i * (invQuad (shift (gram (pre c i) a) r) (a i) /
      (1 + c i * invQuad (shift (gram (pre c i) a) r) (a i))) =
      1 - (1 + c i * invQuad (shift (gram (pre c i) a) r) (a i))⁻¹ := by
    field_simp; ring
  rw [e]; linarith

theorem sum_pre_succ (c f : Fin n → ℝ) (i : Fin n) :
    ∑ j, pre c (i.val + 1) j * f j = (∑ j, pre c i j * f j) + c i * f i := by
  have : ∀ j, pre c (i.val + 1) j * f j = pre c i j * f j + if j = i then c i * f i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [pre]
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have : (j.val < i.val + 1) ↔ j.val < i.val := by omega
      simp [pre, hj, this]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem score_le_one {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    c i * invQuad (shift (gram (pre c (i.val + 1)) a) r) (a i) ≤ 1 := by
  have hA := isRidge_gram (pre_nonneg hc i) a hr
  rw [gram_pre_succ, shift_add_outer, sherman_morrison hA (hc i), ← mul_div_assoc]
  have h0 : 0 ≤ c i * invQuad (shift (gram (pre c i) a) r) (a i) :=
    mul_nonneg (hc i) (hA.invQuad_nonneg _)
  rw [div_le_one (by linarith)]; linarith

theorem deff_step {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    deff (gram (pre c (i.val + 1)) a) r ≤ deff (gram (pre c i) a) r + 1 := by
  rw [deff_pos _ _ hr, deff_pos _ _ hr, sum_pre_succ]
  have h1 := score_le_one hc a i hr
  have h2 : ∑ j, pre c i j * invQuad (shift (gram (pre c (i.val + 1)) a) r) (a j) ≤
      ∑ j, pre c i j * invQuad (shift (gram (pre c i) a) r) (a j) := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pre_nonneg hc i j)
    refine invQuad_anti (isRidge_gram (pre_nonneg hc i) a hr)
      (isRidge_gram (pre_nonneg hc _) a hr) (fun x => ?_) _
    rw [quad_shift, quad_shift]
    linarith [quad_gram_mono (pre_mono hc (Nat.le_succ i.val)) a x]
  linarith

/-- Partial mass of rows in `[m₀, m)`. -/
def pmass (w : Fin n → ℝ) (m₀ m : ℕ) : ℝ :=
  ∑ i, if m₀ ≤ i.val ∧ i.val < m then w i else 0

theorem pmass_self (w : Fin n → ℝ) (m₀ : ℕ) : pmass w m₀ m₀ = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem pmass_succ (w : Fin n → ℝ) {m₀ : ℕ} (i : Fin n) (h : m₀ ≤ i.val) :
    pmass w m₀ (i.val + 1) = pmass w m₀ i + w i := by
  have : ∀ j : Fin n, (if m₀ ≤ j.val ∧ j.val < i.val + 1 then w j else 0) =
      (if m₀ ≤ j.val ∧ j.val < i.val then w j else 0) + if j = i then w i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [h]
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      have : (j.val < i.val + 1) ↔ j.val < i.val := by omega
      simp [hj, this]
  simp only [pmass, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem combine {w A B C X Y : ℝ} (h1 : w ≤ B - A) (h2 : B - C ≤ X) (h5 : X ≤ Y) :
    w - C ≤ -A + Y := by linarith

theorem later_step (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (i : Fin n) (hr : 0 < R p k a w i) :
    w i - psi (pre (coef p w) (i.val + 1)) a (R p k a w (i.val + 1)) ≤
      -psi (pre (coef p w) i) a (R p k a w i) +
        (3 * k + 1) * log (R p k a w (i.val + 1) / R p k a w i) := by
  have hc := coef_nonneg p h.pos
  obtain ⟨_, _, hq⟩ := sol_step hp ha h i
  rw [pinv_of_ridge (isRidge_gram (pre_nonneg hc _) a hr)] at hq
  have h1 := psi_step_ge hc a i hr
  rw [hq, show coef p w i * w i ^ (2 / p) = w i from coef_mul (h.pos i)] at h1
  have hmono := R_mono (p := p) (a := a) hk h.pos (show i.val ≤ i.val + 1 by omega)
  have h2 := psi_drop (pre_nonneg hc (i.val + 1)) a hr hmono
  have h3 := deff_step hc a i hr
  have h4 : deff (gram (pre (coef p w) i) a) (R p k a w i) = 3 * k :=
    (deff_arho_eq hk (pre_nonneg hc i) a hr).1
  have hlog : 0 ≤ log (R p k a w (i.val + 1) / R p k a w i) :=
    log_nonneg ((one_le_div hr).2 hmono)
  have h5 := mul_le_mul_of_nonneg_right
    (show deff (gram (pre (coef p w) (i.val + 1)) a) (R p k a w i) ≤ 3 * k + 1 by linarith) hlog
  exact combine h1 h2 h5

/-- The telescoping argument of Lemma 5.9: the later mass is at most the final potential
minus the initial one, plus the accumulated drop. -/
theorem later' (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (i₀ : ℕ) (hi₀ : i₀ ≤ n) (h₀ : 0 < R p k a w i₀) :
    pmass w i₀ n ≤ psi (pre (coef p w) n) a (R p k a w n) -
      psi (pre (coef p w) i₀) a (R p k a w i₀) +
        (3 * k + 1) * log (R p k a w n / R p k a w i₀) := by
  have ind : ∀ m, i₀ + m ≤ n →
      pmass w i₀ (i₀ + m) - psi (pre (coef p w) (i₀ + m)) a (R p k a w (i₀ + m)) ≤
        -psi (pre (coef p w) i₀) a (R p k a w i₀) +
          (3 * k + 1) * log (R p k a w (i₀ + m) / R p k a w i₀) := by
    intro m
    induction m with
    | zero => intro _; simp [pmass_self]
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      let i : Fin n := ⟨i₀ + m, by omega⟩
      have hmono := R_mono (p := p) (a := a) hk h.pos (Nat.le_add_right i₀ m)
      have hr : 0 < R p k a w (i₀ + m) := h₀.trans_le hmono
      have hr' : 0 < R p k a w (i₀ + m + 1) :=
        hr.trans_le (R_mono (p := p) (a := a) hk h.pos (show i₀ + m ≤ i₀ + m + 1 by omega))
      have hst := later_step hp hk ha h i hr
      have hpm := pmass_succ w i (Nat.le_add_right i₀ m)
      change pmass w i₀ (i₀ + m + 1) = pmass w i₀ (i₀ + m) + w i at hpm
      change w i - psi (pre (coef p w) (i₀ + m + 1)) a (R p k a w (i₀ + m + 1)) ≤
        -psi (pre (coef p w) (i₀ + m)) a
        (R p k a w (i₀ + m)) + (3 * k + 1) * log (R p k a w (i₀ + m + 1) / R p k a w (i₀ + m))
        at hst
      have hlog : log (R p k a w (i₀ + m + 1) / R p k a w i₀) =
          log (R p k a w (i₀ + m) / R p k a w i₀) +
            log (R p k a w (i₀ + m + 1) / R p k a w (i₀ + m)) := by
        rw [log_div hr'.ne' h₀.ne', log_div hr.ne' h₀.ne', log_div hr'.ne' hr.ne']; ring
      rw [← add_assoc, hpm, hlog]
      linarith
  have := ind (n - i₀) (by omega)
  rw [Nat.add_sub_cancel' hi₀] at this
  linarith

theorem pmass_eq_filter (w : Fin n → ℝ) (i₀ : Fin n) :
    ∑ i ∈ univ.filter (i₀ ≤ ·), w i = pmass w i₀ n := by
  rw [sum_filter, pmass]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i₀ ≤ i
  · rw [ite_eq_left hi, ite_eq_left ⟨hi, i.isLt⟩]
  · rw [ite_eq_right hi, ite_eq_right fun h => hi h.1]

/-- Lemma 5.9 in the notation of the public statement. -/
theorem later'' (hp : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, a i ≠ 0)
    (h : IsAdaptive p k a w) (i₀ : Fin n)
    (h₀ : 0 < adaptiveRho k (gramBefore p a w i₀)) :
    ∑ i ∈ univ.filter (i₀ ≤ ·), w i ≤
      log (shift ((adaptiveRho k (G p a w))⁻¹ • G p a w) 1).det +
        (3 * k + 1) * log (adaptiveRho k (G p a w) / adaptiveRho k (gramBefore p a w i₀)) := by
  have h1 := later' hp hk ha h i₀ i₀.isLt.le h₀
  have hfin : 0 < R p k a w n := h₀.trans_le (R_mono (p := p) (a := a) hk h.pos i₀.isLt.le)
  have hnn := psi_nonneg (pc_nonneg (p := p) h.pos i₀) a (r := R p k a w i₀) h₀
  have e3 := psi_eq_det (pre (coef p w) n) a hfin (pc_nonneg h.pos n)
  rw [← e3, pre_full, R_full] at h1
  rw [pmass_eq_filter]
  change _ ≤ log (shift ((adaptiveRho k (G p a w))⁻¹ • gram (coef p w) a) 1).det +
        (3 * k + 1) * log (adaptiveRho k (G p a w) / R p k a w i₀)
  linarith

end RidgeLewis.AdaptAux
