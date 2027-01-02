import GibbsLewis.Common

/-! # Infrastructure for the lower bound: expectations and integration by parts -/

namespace GibbsLewis.LowerAux

open MeasureTheory Real Finset Set

variable {n d : ℕ}

/-! ### Inner products -/

theorem dot_comm (x y : Vec d) : dot x y = dot y x := by
  unfold dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add (a x y : Vec d) : dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub (a x y : Vec d) : dot a (x - y) = dot a x - dot a y := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul (a x : Vec d) (c : ℝ) : dot a (c • x) = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_line (a x y : Vec d) (s : ℝ) : dot a (x + s • y) = dot a x + s * dot a y := by
  rw [dot_add, dot_smul]

theorem dot_self_nonneg (x : Vec d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)

theorem dot_sq_le (a x : Vec d) : dot a x ^ 2 ≤ dot a a * dot x x := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a x
  simpa [dot, sq] using this

theorem continuous_dot (a : Vec d) : Continuous fun x => dot a x := by
  unfold dot
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

theorem continuous_dot_self : Continuous fun x : Vec d => dot x x := by
  unfold dot
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul (continuous_apply k)

theorem measurable_dot (a : Vec d) : Measurable fun x => dot a x := (continuous_dot a).measurable

/-! ### Admissible integrands -/

/-- Measurable functions of at most quadratic growth on `ℝ`. -/
structure Good1 (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ t, |f t| ≤ C * (1 + t ^ 2)

theorem Good1.of_bdd {f : ℝ → ℝ} (hm : Measurable f) (C : ℝ) (h : ∀ t, |f t| ≤ C) : Good1 f := by
  refine ⟨hm, C, fun t => ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (h t)
  nlinarith [h t, sq_nonneg t, mul_nonneg hC (sq_nonneg t)]

/-- Measurable functions of polynomial growth on `ℝ^d`. -/
structure Good (f : Vec d → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + dot x x) ^ k

theorem one_le_base (x : Vec d) : 1 ≤ 1 + dot x x := by linarith [dot_self_nonneg x]

theorem Good.const (c : ℝ) : Good (fun _ : Vec d => c) :=
  ⟨measurable_const, |c|, 0, abs_nonneg _, fun _ => by simp⟩

theorem Good.congr {f g : Vec d → ℝ} (hf : Good f) (h : ∀ x, f x = g x) : Good g := by
  have : f = g := funext h
  exact this ▸ hf

theorem Good.of_le {f g : Vec d → ℝ} (hg : Good g) (hm : Measurable f) (h : ∀ x, |f x| ≤ |g x|) :
    Good f := by
  obtain ⟨C, k, hC, hb⟩ := hg.bound
  exact ⟨hm, C, k, hC, fun x => (h x).trans (hb x)⟩

theorem Good.lift {f : Vec d → ℝ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C * (1 + dot x x) ^ k) {j : ℕ} (hj : k ≤ j) (x : Vec d) :
    |f x| ≤ C * (1 + dot x x) ^ j :=
  (hb x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_base x) hj) hC)

theorem Good.add {f g : Vec d → ℝ} (hf : Good f) (hg : Good g) : Good fun x => f x + g x := by
  obtain ⟨C, k, hC, hb⟩ := hf.bound
  obtain ⟨D, l, hD, hc⟩ := hg.bound
  refine ⟨hf.meas.add hg.meas, C + D, k + l, add_nonneg hC hD, fun x => ?_⟩
  have := Good.lift hC hb (Nat.le_add_right k l) x
  have := Good.lift hD hc (Nat.le_add_left l k) x
  have := abs_add_le (f x) (g x)
  linarith

theorem Good.mul {f g : Vec d → ℝ} (hf : Good f) (hg : Good g) : Good fun x => f x * g x := by
  obtain ⟨C, k, hC, hb⟩ := hf.bound
  obtain ⟨D, l, hD, hc⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas, C * D, k + l, mul_nonneg hC hD, fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |f x| * |g x| ≤ (C * (1 + dot x x) ^ k) * (D * (1 + dot x x) ^ l) :=
        mul_le_mul (hb x) (hc x) (abs_nonneg _) ((abs_nonneg _).trans (hb x))
    _ = _ := by ring

theorem Good.cmul {f : Vec d → ℝ} (c : ℝ) (hf : Good f) : Good fun x => c * f x :=
  (Good.const c).mul hf

theorem Good.sub {f g : Vec d → ℝ} (hf : Good f) (hg : Good g) : Good fun x => f x - g x :=
  (hf.add (hg.cmul (-1))).congr fun x => by ring

theorem Good.sq {f : Vec d → ℝ} (hf : Good f) : Good fun x => f x ^ 2 :=
  (hf.mul hf).congr fun x => by ring

theorem Good.sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} (hf : ∀ i, Good (f i)) :
    Good fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.const (d := d) 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

theorem Good.comp {f : ℝ → ℝ} (hf : Good1 f) (a : Vec d) : Good fun x => f (dot a x) := by
  obtain ⟨C, hb⟩ := hf.bound
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hb 0); simpa using this
  have ha := dot_self_nonneg a
  refine ⟨hf.meas.comp (measurable_dot a), C * (1 + dot a a), 1, by positivity, fun x => ?_⟩
  have hx := dot_self_nonneg x
  have : 1 + dot a x ^ 2 ≤ (1 + dot a a) * (1 + dot x x) := by nlinarith [dot_sq_le a x]
  rw [pow_one, mul_assoc]
  exact (hb _).trans (mul_le_mul_of_nonneg_left this hC)

theorem abs_le_one_add_sq (t : ℝ) : |t| ≤ 1 + t ^ 2 := by
  nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]

theorem rpow_le_one_add_sq {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (he2 : e ≤ 2) :
    t ^ e ≤ 1 + t ^ 2 := by
  rcases le_total t 1 with h | h
  · nlinarith [rpow_le_one ht h he, sq_nonneg t]
  · have := rpow_le_rpow_of_exponent_le h he2
    rw [rpow_two] at this; linarith

theorem good1_id : Good1 fun t => t := ⟨measurable_id, 1, fun t => by simpa using abs_le_one_add_sq t⟩

theorem Good.dot (a : Vec d) : Good fun x => dot a x := Good.comp good1_id a

theorem measurable_abs' {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x => |f x| := continuous_abs.measurable.comp hf

theorem good1_abspow {e : ℝ} (he : 0 ≤ e) (he2 : e ≤ 2) : Good1 fun t => |t| ^ e :=
  ⟨(measurable_abs' measurable_id).pow_const e, 1, fun t => by
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg t) _), one_mul]
    simpa using rpow_le_one_add_sq (abs_nonneg t) he he2⟩

/-! ### The score -/

/-- Odd extension of `t ↦ t ^ q`, with value `0` at `0`. -/
noncomputable def spow (q t : ℝ) : ℝ :=
  if 0 < t then t ^ q else if t < 0 then -((-t) ^ q) else 0

theorem spow_pos (q : ℝ) {t : ℝ} (ht : 0 < t) : spow q t = t ^ q := by simp [spow, ht]
theorem spow_neg' (q : ℝ) {t : ℝ} (ht : t < 0) : spow q t = -((-t) ^ q) := by
  simp [spow, ht, ht.not_gt]
theorem spow_zero (q : ℝ) : spow q 0 = 0 := by simp [spow]

theorem spow_neg (q t : ℝ) : spow q (-t) = -spow q t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [spow_neg' q h, spow_pos q (neg_pos.2 h)]; simp
  · simp [spow_zero]
  · rw [spow_pos q h, spow_neg' q (neg_lt_zero.2 h)]; simp

theorem abs_spow_le (q t : ℝ) : |spow q t| ≤ |t| ^ q := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [spow_neg' q h, abs_neg, abs_of_neg h, abs_of_nonneg (rpow_nonneg (neg_pos.2 h).le _)]
  · rw [spow_zero, abs_zero]; exact rpow_nonneg le_rfl _
  · rw [spow_pos q h, abs_of_pos h, abs_of_nonneg (rpow_nonneg h.le _)]

theorem spow_mul (q : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) : spow q (r * t) = r ^ q * spow q t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [spow_neg' q h, spow_neg' q (mul_neg_of_pos_of_neg hr h), ← mul_neg,
      mul_rpow hr.le (neg_pos.2 h).le]; ring
  · simp [spow_zero]
  · rw [spow_pos q h, spow_pos q (mul_pos hr h), mul_rpow hr.le h.le]

theorem measurable_spow (q : ℝ) : Measurable (spow q) := by
  unfold spow
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const q)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.neg.pow_const q).neg measurable_const)

theorem good1_spow {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2) : Good1 (spow q) :=
  ⟨measurable_spow q, 1, fun t => by
    rw [one_mul]
    exact (abs_spow_le q t).trans (by simpa using rpow_le_one_add_sq (abs_nonneg t) hq hq2)⟩

/-- `φ(t) = p sgn(t) |t|^(p-1)`, with `φ(0) = 0`. -/
noncomputable def phi (p t : ℝ) : ℝ := p * spow (p - 1) t

theorem Good1.cmul {f : ℝ → ℝ} (c : ℝ) (hf : Good1 f) : Good1 fun t => c * f t := by
  obtain ⟨C, hb⟩ := hf.bound
  refine ⟨hf.meas.const_mul c, |c| * C, fun t => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb t) (abs_nonneg c)

theorem good1_phi {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) : Good1 (phi p) :=
  (good1_spow (by linarith) (by linarith)).cmul p

/-- `⟨y, ∇F(x)⟩`. -/
noncomputable def score (p : ℝ) (u : Fin n → Vec d) (w : Fin n → ℝ) (y x : Vec d) : ℝ :=
  ∑ i, w i * dot (u i) y * phi p (dot (u i) x)

theorem good_score {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2) (u : Fin n → Vec d) (w : Fin n → ℝ)
    (y : Vec d) : Good (score p u w y) :=
  Good.sum _ fun i => (Good.comp (good1_phi hp hp2) (u i)).cmul _

theorem score_sub_smul (p : ℝ) (u : Fin n → Vec d) (w : Fin n → ℝ) (v a x : Vec d) (c : ℝ) :
    score p u w (v - c • a) x = score p u w v x - c * score p u w a x := by
  simp only [score, dot_sub, dot_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem hasDerivAt_abspow (p : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => |s| ^ p) (phi p t) t := by
  rcases ht.lt_or_gt with h | h
  · have h1 : HasDerivAt (fun s : ℝ => (-s) ^ p) (-1 * p * (-t) ^ (p - 1)) t :=
      (hasDerivAt_id' t).fun_neg.rpow_const (Or.inl (neg_pos.2 h).ne')
    have h2 : (fun s : ℝ => |s| ^ p) =ᶠ[nhds t] fun s => (-s) ^ p := by
      filter_upwards [eventually_lt_nhds h] with s hs
      rw [abs_of_neg hs]
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [phi, spow_neg' _ h]; ring
  · have h1 : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
      hasDerivAt_rpow_const (Or.inl h.ne')
    have h2 : (fun s : ℝ => |s| ^ p) =ᶠ[nhds t] fun s => s ^ p := by
      filter_upwards [eventually_gt_nhds h] with s hs
      rw [abs_of_pos hs]
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [phi, spow_pos _ h]

theorem continuous_abspow {p : ℝ} (hp : 0 ≤ p) : Continuous fun s : ℝ => |s| ^ p :=
  (continuous_rpow_const hp).comp continuous_abs

theorem continuous_energy {p : ℝ} (hp : 0 ≤ p) (u : Fin n → Vec d) (w : Fin n → ℝ) :
    Continuous (frameEnergy p u w) := by
  unfold frameEnergy
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_abspow hp).comp (continuous_dot (u i)))

/-! ### Expectations -/

/-- Shorthand for the Gibbs expectation in Lewis coordinates. -/
noncomputable abbrev ex (p : ℝ) (u : Fin n → Vec d) (w : Fin n → ℝ) (f : Vec d → ℝ) : ℝ :=
  gibbsExp (frameEnergy p u w) f

section Exp
variable {p : ℝ} {u : Fin n → Vec d} {w : Fin n → ℝ} {f g : Vec d → ℝ}

theorem ex_congr (h : ∀ x, f x = g x) : ex p u w f = ex p u w g := by
  rw [funext h]

theorem ex_cmul (c : ℝ) (f : Vec d → ℝ) : ex p u w (fun x => c * f x) = c * ex p u w f := by
  simp only [ex, gibbsExp, mul_assoc, integral_const_mul, mul_div_assoc]

variable (hp : 0 < p) (hF : IsFrame u w)
include hp hF

theorem Good.int (hf : Good f) : Integrable fun x => f x * exp (-frameEnergy p u w x) := by
  obtain ⟨C, k, _, hb⟩ := hf.bound
  exact integrable_frame_mul p hp hF f hf.meas C k hb

theorem ex_const (c : ℝ) : ex p u w (fun _ => c) = c := by
  have := (frame_mass_pos p hp hF).ne'
  simp only [ex, gibbsExp, integral_const_mul]
  field_simp

theorem ex_add (hf : Good f) (hg : Good g) :
    ex p u w (fun x => f x + g x) = ex p u w f + ex p u w g := by
  simp only [ex, gibbsExp, add_mul]
  rw [integral_add (hf.int hp hF) (hg.int hp hF), add_div]

theorem ex_sub (hf : Good f) (hg : Good g) :
    ex p u w (fun x => f x - g x) = ex p u w f - ex p u w g := by
  simp only [ex, gibbsExp, sub_mul]
  rw [integral_sub (hf.int hp hF) (hg.int hp hF), sub_div]

theorem ex_mono (hf : Good f) (hg : Good g) (h : ∀ x, f x ≤ g x) : ex p u w f ≤ ex p u w g := by
  simp only [ex, gibbsExp]
  exact div_le_div_of_nonneg_right
    (integral_mono (hf.int hp hF) (hg.int hp hF) fun x =>
      mul_le_mul_of_nonneg_right (h x) (exp_pos _).le) (frame_mass_pos p hp hF).le

theorem ex_sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ} (hf : ∀ i, Good (f i)) :
    ex p u w (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ex p u w (f i) := by
  simp only [ex, gibbsExp, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => (hf i).int hp hF, Finset.sum_div]

/-- Integrate a pointwise inequality between linear combinations. -/
theorem ex_comb {f1 f2 f3 g1 g2 : Vec d → ℝ} (h1 : Good f1) (h2 : Good f2) (h3 : Good f3)
    (k1 : Good g1) (k2 : Good g2) (a b c e l m o : ℝ)
    (h : ∀ x, a * f1 x + b * f2 x + c * f3 x + e ≤ l * g1 x + m * g2 x + o) :
    a * ex p u w f1 + b * ex p u w f2 + c * ex p u w f3 + e ≤
      l * ex p u w g1 + m * ex p u w g2 + o := by
  have L := ((h1.cmul a).add (h2.cmul b)).add (h3.cmul c)
  have R := (k1.cmul l).add (k2.cmul m)
  have := ex_mono hp hF (L.add (Good.const e)) (R.add (Good.const o)) h
  rwa [ex_add hp hF L (Good.const e), ex_add hp hF ((h1.cmul a).add (h2.cmul b)) (h3.cmul c),
    ex_add hp hF (h1.cmul a) (h2.cmul b), ex_add hp hF R (Good.const o),
    ex_add hp hF (k1.cmul l) (k2.cmul m), ex_cmul, ex_cmul, ex_cmul, ex_cmul, ex_cmul,
    ex_const hp hF, ex_const hp hF] at this

/-- AM-GM in expectation. -/
theorem ex_amgm (hf : Good f) (hg : Good g) (l : ℝ) :
    2 * l * ex p u w (fun x => f x * g x) ≤
      l ^ 2 * ex p u w (fun x => f x * f x) + ex p u w (fun x => g x * g x) := by
  have := ex_comb hp hF (hf.mul hg) (Good.const 0) (Good.const 0) (hf.mul hf) (hg.mul hg)
    (2 * l) 0 0 0 (l ^ 2) 1 0 fun x => by nlinarith [sq_nonneg (l * f x - g x)]
  linarith

end Exp

theorem ex_nonneg {p : ℝ} {u : Fin n → Vec d} {w : Fin n → ℝ} {f : Vec d → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ ex p u w f :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (h x) (exp_pos _).le)
    (integral_nonneg fun _ => (exp_pos _).le)

/-! ### Integration by parts -/

/-- `f'` is a derivative of `f` off the countable set `S`. -/
def Piecewise (f f' : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Continuous f ∧ S.Countable ∧ ∀ t ∉ S, HasDerivAt f (f' t) t

theorem line_deriv (f f' : ℝ → ℝ) (S : Set ℝ) (b m : ℝ) (h : m = 0 ∨ Piecewise f f' S) :
    Continuous (fun s : ℝ => f (b + s * m)) ∧ ∃ T : Set ℝ, T.Countable ∧
      ∀ s ∉ T, HasDerivAt (fun s : ℝ => f (b + s * m)) (f' (b + s * m) * m) s := by
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, add_zero]
    exact ⟨continuous_const, ∅, countable_empty, fun s _ => hasDerivAt_const s _⟩
  obtain ⟨hc, hS, hd⟩ := h.resolve_left hm
  refine ⟨hc.comp (by fun_prop), (fun t => (t - b) / m) '' S, hS.image _, fun s hs => ?_⟩
  have hs' : b + s * m ∉ S := fun hin => hs ⟨_, hin, by field_simp; ring⟩
  have hl : HasDerivAt (fun s : ℝ => b + s * m) (1 * m) s :=
    ((hasDerivAt_id' s).mul_const m).const_add b
  rw [one_mul] at hl
  exact HasDerivAt.comp (h := fun s : ℝ => b + s * m) s (hd _ hs') hl

section IBP
variable {p : ℝ} {u : Fin n → Vec d} {w : Fin n → ℝ}

/-- Integration by parts along `y`. If `⟨a, y⟩ = 0`, `f` need only be measurable. -/
theorem ibp (hp : 1 ≤ p) (hp2 : p ≤ 2) (hF : IsFrame u w) (a y : Vec d) (f f' : ℝ → ℝ)
    (S : Set ℝ) (hf : Good1 f) (hf' : Good1 f') (h : dot a y = 0 ∨ Piecewise f f' S) :
    ex p u w (fun x => f (dot a x) * score p u w y x) =
      dot a y * ex p u w (fun x => f' (dot a x)) := by
  have hp0 : 0 < p := by linarith
  have hA : Good fun x => f (dot a x) := Good.comp hf a
  have hB : Good fun x => f (dot a x) * score p u w y x := hA.mul (good_score hp hp2 u w y)
  have hC : Good fun x => dot a y * f' (dot a x) := (Good.comp hf' a).cmul _
  have hD := hC.sub hB
  have hρ : Measurable fun x => exp (-frameEnergy p u w x) :=
    measurable_exp.comp (continuous_energy hp0.le u w).measurable.neg
  have hρ1 : ∀ x, exp (-frameEnergy p u w x) ≤ 1 := fun x => by
    rw [exp_le_one_iff, neg_nonpos]
    exact (rpow_nonneg (dot_self_nonneg x) _).trans (frameEnergy_ge p hp0 hp2 hF x)
  have key := integral_lineDeriv_eq_zero y
    (fun x => f (dot a x) * exp (-frameEnergy p u w x))
    (fun x => (dot a y * f' (dot a x) - f (dot a x) * score p u w y x) *
      exp (-frameEnergy p u w x))
    (hA.meas.mul hρ) (hD.meas.mul hρ) (hA.int hp0 hF) (hD.int hp0 hF) ?_
  · rw [← ex_cmul]
    have := ex_sub hp0 hF hC hB
    have h0 : ex p u w (fun x => dot a y * f' (dot a x) - f (dot a x) * score p u w y x) = 0 := by
      simp only [ex, gibbsExp]; rw [key, zero_div]
    linarith
  intro x
  obtain ⟨C, k, _, hb⟩ := hD.bound
  have hline : Continuous fun s : ℝ => x + s • y := by fun_prop
  have hdom : Continuous fun s : ℝ => C * (1 + dot (x + s • y) (x + s • y)) ^ k :=
    continuous_const.mul ((continuous_const.add (continuous_dot_self.comp hline)).pow k)
  have hint : IntervalIntegrable (fun s : ℝ =>
      (dot a y * f' (dot a (x + s • y)) - f (dot a (x + s • y)) * score p u w y (x + s • y)) *
      exp (-frameEnergy p u w (x + s • y))) volume 0 1 := by
    refine IntervalIntegrable.mono_fun' (hdom.intervalIntegrable 0 1)
      ((hD.meas.mul hρ).comp hline.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hρ1 _)).trans (hb _)
  refine ⟨hint, ?_⟩
  obtain ⟨hcf, T, hT, hdf⟩ := line_deriv f f' S (dot a x) (dot a y) h
  have hE := fun i => line_deriv (fun t => |t| ^ p) (phi p) {0} (dot (u i) x) (dot (u i) y)
    (Or.inr ⟨continuous_abspow hp0.le, countable_singleton _, fun t ht => hasDerivAt_abspow p ht⟩)
  choose hcE U hU hdE using hE
  let G : ℝ → ℝ := fun s => f (dot a x + s * dot a y) *
    exp (-∑ i, w i * |dot (u i) x + s * dot (u i) y| ^ p)
  let G' : ℝ → ℝ := fun s =>
    (dot a y * f' (dot a x + s * dot a y) - f (dot a x + s * dot a y) *
      ∑ i, w i * dot (u i) y * phi p (dot (u i) x + s * dot (u i) y)) *
    exp (-∑ i, w i * |dot (u i) x + s * dot (u i) y| ^ p)
  have eG : ∀ s : ℝ, f (dot a (x + s • y)) * exp (-frameEnergy p u w (x + s • y)) = G s := by
    intro s; simp only [G, frameEnergy, dot_line]
  have eG' : (fun s : ℝ =>
      (dot a y * f' (dot a (x + s • y)) - f (dot a (x + s • y)) * score p u w y (x + s • y)) *
      exp (-frameEnergy p u w (x + s • y))) = G' := by
    funext s; simp only [G', frameEnergy, score, dot_line]
  have e1 := eG 1
  have e0 := eG 0
  simp only [one_smul, zero_smul, add_zero] at e1 e0
  rw [eG'] at hint ⊢
  rw [e1, e0]
  refine integral_eq_of_hasDerivAt_off_countable_of_le G G' zero_le_one
    (hT.union (countable_iUnion hU)) ?_ ?_ hint
  · exact (hcf.mul (continuous_exp.comp
      (continuous_finsetSum _ fun i _ => continuous_const.mul (hcE i)).neg)).continuousOn
  · rintro s ⟨_, hs⟩
    rw [mem_union, not_or, mem_iUnion, not_exists] at hs
    have h1 := hdf s hs.1
    have h2 : HasDerivAt (fun s : ℝ => ∑ i, w i * |dot (u i) x + s * dot (u i) y| ^ p)
        (∑ i, w i * (phi p (dot (u i) x + s * dot (u i) y) * dot (u i) y)) s :=
      HasDerivAt.fun_sum fun i _ => (hdE i s (hs.2 i)).const_mul (w i)
    refine (h1.fun_mul h2.fun_neg.exp).congr_deriv ?_
    have : ∑ i, w i * (phi p (dot (u i) x + s * dot (u i) y) * dot (u i) y) =
        ∑ i, w i * dot (u i) y * phi p (dot (u i) x + s * dot (u i) y) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; simp only [G']; ring

end IBP

end GibbsLewis.LowerAux
