import GibbsLewis.LowerAux

/-! # The self-consistent Fisher information bound -/

namespace GibbsLewis.LowerAux

open MeasureTheory Real Finset Set

variable {n d : ℕ}

/-! ### Scalar inequalities -/

theorem bdd_amgm {e b h : ℝ} (he : |e| ≤ b) : 2 * (e * h) ≤ b * (1 + h * h) := by
  obtain ⟨h1, h2⟩ := abs_le.1 he
  have hb : 0 ≤ b := by linarith
  rcases le_total 0 h with hh | hh
  · nlinarith [mul_nonneg hb (sq_nonneg (1 - h)), mul_le_mul_of_nonneg_right h2 hh]
  · nlinarith [mul_nonneg hb (sq_nonneg (1 + h)), mul_le_mul_of_nonpos_right h1 hh]

theorem bernoulli {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    z ^ q ≤ (1 - q) + q * z := by
  have := rpow_one_add_le_one_add_mul_self (s := z - 1) (by linarith) hq hq1
  rw [add_sub_cancel] at this
  linarith

/-! ### The Lipschitz part of `spow` -/

/-- `max |z| 1`. -/
noncomputable def outer (z : ℝ) : ℝ := max |z| 1

/-- The Lipschitz part `χ` of `spow q`, normalized so that the kink is at `1`:
`χ z = q z` for `|z| ≤ 1` and `χ z = sgn z (|z|^q - (1-q))` beyond. -/
noncomputable def chi (q z : ℝ) : ℝ := z / outer z * (outer z ^ q - (1 - q))

noncomputable def dchi (q z : ℝ) : ℝ := q * outer z ^ (q - 1)

theorem one_le_outer (z : ℝ) : 1 ≤ outer z := le_max_right _ _
theorem outer_pos (z : ℝ) : 0 < outer z := lt_of_lt_of_le one_pos (one_le_outer z)

theorem continuous_outer : Continuous outer := continuous_abs.max continuous_const

theorem continuous_chi (q : ℝ) : Continuous (chi q) := by
  have h : Continuous fun z => outer z ^ q :=
    continuous_outer.rpow_const fun z => Or.inl (outer_pos z).ne'
  exact (continuous_id.div continuous_outer fun z => (outer_pos z).ne').mul
    (h.sub continuous_const)

theorem continuous_dchi (q : ℝ) : Continuous (dchi q) :=
  continuous_const.mul (continuous_outer.rpow_const fun z => Or.inl (outer_pos z).ne')

theorem chi_in (q : ℝ) {z : ℝ} (hz : |z| ≤ 1) : chi q z = q * z := by
  rw [chi, outer, max_eq_right hz, one_rpow]; ring

theorem chi_out (q : ℝ) {z : ℝ} (hz : 1 ≤ z) : chi q z = z ^ q - (1 - q) := by
  have h0 : 0 < z := by linarith
  rw [chi, outer, abs_of_pos h0, max_eq_left hz, div_self h0.ne', one_mul]

theorem chi_neg (q z : ℝ) : chi q (-z) = -chi q z := by
  simp only [chi, outer, abs_neg]; ring

theorem chi_out_neg (q : ℝ) {z : ℝ} (hz : z ≤ -1) : chi q z = -((-z) ^ q - (1 - q)) := by
  rw [← chi_out q (z := -z) (by linarith), chi_neg, neg_neg]

theorem dchi_in (q : ℝ) {z : ℝ} (hz : |z| ≤ 1) : dchi q z = q := by
  rw [dchi, outer, max_eq_right hz, one_rpow, mul_one]

theorem dchi_nonneg {q : ℝ} (hq : 0 ≤ q) (z : ℝ) : 0 ≤ dchi q z :=
  mul_nonneg hq (rpow_nonneg (outer_pos z).le _)

theorem dchi_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (z : ℝ) : dchi q z ≤ q :=
  mul_le_of_le_one_right hq (rpow_le_one_of_one_le_of_nonpos (one_le_outer z) (by linarith))

theorem piecewise_chi (q : ℝ) : Piecewise (chi q) (dchi q) {-1, 1} := by
  refine ⟨continuous_chi q, (countable_singleton _).insert _, fun z hz => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  rcases lt_or_gt_of_ne hz.1 with h | h
  · have h1 : HasDerivAt (fun s : ℝ => -((-s) ^ q - (1 - q)))
        (-(-1 * q * (-z) ^ (q - 1))) z :=
      (((hasDerivAt_id' z).fun_neg.rpow_const (Or.inl (by linarith))).sub_const _).fun_neg
    have h2 : chi q =ᶠ[nhds z] fun s => -((-s) ^ q - (1 - q)) := by
      filter_upwards [eventually_lt_nhds h] with s hs using chi_out_neg q hs.le
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [dchi, outer, abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
  rcases lt_or_gt_of_ne hz.2 with h' | h'
  · have h1 : HasDerivAt (fun s : ℝ => q * s) (q * 1) z := (hasDerivAt_id' z).const_mul q
    have h2 : chi q =ᶠ[nhds z] fun s => q * s := by
      filter_upwards [Ioo_mem_nhds h h'] with s hs using chi_in q (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [dchi_in q (abs_le.2 ⟨h.le, h'.le⟩), mul_one]
  · have h1 : HasDerivAt (fun s : ℝ => s ^ q - (1 - q)) (q * z ^ (q - 1)) z :=
      (hasDerivAt_rpow_const (Or.inl (by linarith))).sub_const _
    have h2 : chi q =ᶠ[nhds z] fun s => s ^ q - (1 - q) := by
      filter_upwards [eventually_gt_nhds h'] with s hs using chi_out q hs.le
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    rw [dchi, outer, abs_of_pos (by linarith), max_eq_left h'.le]

theorem resid_pos {q z : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hz : 0 < z) :
    |spow q z - chi q z| ≤ 1 - q := by
  rw [spow_pos q hz, abs_le]
  rcases le_total z 1 with h | h
  · rw [chi_in q (by rwa [abs_of_pos hz])]
    have h1 : z ≤ z ^ q := by simpa using rpow_le_rpow_of_exponent_ge hz h hq1
    have h2 := bernoulli hz.le hq hq1
    have h3 : q * z ≤ z := mul_le_of_le_one_left hz.le hq1
    constructor <;> linarith
  · rw [chi_out q h]; constructor <;> linarith

theorem resid_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (z : ℝ) :
    |spow q z - chi q z| ≤ 1 - q := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · have := resid_pos hq hq1 (neg_pos.2 h)
    rw [spow_neg, chi_neg, neg_sub_neg, abs_sub_comm] at this
    exact this
  · rw [spow_zero, chi_in q (by simp)]; simpa using hq1
  · exact resid_pos hq hq1 h

theorem good1_chi {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) : Good1 (chi q) := by
  refine ⟨(continuous_chi q).measurable, 2, fun z => ?_⟩
  have h1 := resid_le hq hq1 z
  have h2 := (abs_spow_le q z).trans (rpow_le_one_add_sq (abs_nonneg z) hq (by linarith))
  rw [sq_abs] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [sq_nonneg z]

theorem good1_dchi {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) : Good1 (dchi q) :=
  Good1.of_bdd (continuous_dchi q).measurable q fun z => by
    rw [abs_of_nonneg (dchi_nonneg hq z)]; exact dchi_le hq hq1 z

/-! ### Clipping -/

noncomputable def clip (z : ℝ) : ℝ := max (-1) (min 1 z)

noncomputable def dclip (z : ℝ) : ℝ := if |z| < 1 then 1 else 0

theorem continuous_clip : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clip_in {z : ℝ} (hz : |z| ≤ 1) : clip z = z := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  rw [clip, min_eq_right h2, max_eq_right h1]

theorem abs_clip_le (z : ℝ) : |clip z| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem dclip_in {z : ℝ} (hz : |z| < 1) : dclip z = 1 := by simp [dclip, hz]
theorem dclip_out {z : ℝ} (hz : 1 ≤ |z|) : dclip z = 0 := by simp [dclip, hz.not_gt]

theorem piecewise_clip : Piecewise clip dclip {-1, 1} := by
  refine ⟨continuous_clip, (countable_singleton _).insert _, fun z hz => ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  rcases lt_or_gt_of_ne hz.1 with h | h
  · rw [dclip_out (by rw [abs_of_neg (by linarith)]; linarith)]
    refine (hasDerivAt_const z (-1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with s hs
    rw [clip, min_eq_right (by linarith), max_eq_left hs.le]
  rcases lt_or_gt_of_ne hz.2 with h' | h'
  · rw [dclip_in (abs_lt.2 ⟨h, h'⟩)]
    refine (hasDerivAt_id' z).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with s hs using clip_in (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
  · rw [dclip_out (by rw [abs_of_pos (by linarith)]; linarith)]
    refine (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h'] with s hs
    rw [clip, min_eq_left hs.le, max_eq_right (by norm_num)]

theorem good1_clip : Good1 clip := Good1.of_bdd continuous_clip.measurable 1 abs_clip_le

theorem good1_dclip : Good1 dclip := by
  refine Good1.of_bdd ?_ 1 fun z => ?_
  · exact Measurable.ite (measurableSet_lt (measurable_abs' measurable_id) measurable_const)
      measurable_const measurable_const
  · unfold dclip; split_ifs <;> simp

/-! ### Rescaling -/

theorem Good1.scale {f : ℝ → ℝ} (hf : Good1 f) (r : ℝ) : Good1 fun t => f (t / r) := by
  obtain ⟨C, hb⟩ := hf.bound
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hb 0); simpa using this
  refine ⟨hf.meas.comp (measurable_id.div_const r), C * (1 + (1 / r) ^ 2), fun t => ?_⟩
  rw [mul_assoc]
  refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have : (t / r) ^ 2 = (1 / r) ^ 2 * t ^ 2 := by ring
  rw [this]; nlinarith [sq_nonneg (1 / r), sq_nonneg t]

theorem Piecewise.scale {f f' : ℝ → ℝ} {S : Set ℝ} (h : Piecewise f f' S) {r : ℝ} (hr : 0 < r) :
    Piecewise (fun t => f (t / r)) (fun t => 1 / r * f' (t / r)) ((fun z => z * r) '' S) := by
  obtain ⟨hc, hS, hd⟩ := h
  refine ⟨hc.comp (continuous_id.div_const r), hS.image _, fun t ht => ?_⟩
  have ht' : t / r ∉ S := fun hin => ht ⟨_, hin, div_mul_cancel₀ t hr.ne'⟩
  have := HasDerivAt.comp (h := fun t : ℝ => t / r) t (hd _ ht') ((hasDerivAt_id' t).div_const r)
  exact this.congr_deriv (mul_comm _ _)

theorem good_scaled {f : ℝ → ℝ} (hf : Good1 f) (r : ℝ) (a : Vec d) :
    Good fun x => f (dot a x / r) := Good.comp (hf.scale r) a

theorem good1_const (c : ℝ) : Good1 fun _ => c := Good1.of_bdd measurable_const |c| fun _ => le_rfl

theorem piecewise_id : Piecewise (fun t => t) (fun _ => 1) ∅ :=
  ⟨continuous_id, countable_empty, fun t _ => hasDerivAt_id' t⟩

/-! ### Fisher information -/

section Main
variable {p : ℝ} {u : Fin n → Vec d} {w : Fin n → ℝ}

/-- `η i = E[φ(t_i) ⟨u_i, ∇F⟩]`. -/
noncomputable def eta (p : ℝ) (u : Fin n → Vec d) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ex p u w fun x => phi p (dot (u i) x) * score p u w (u i) x

theorem iso_sq (hF : IsFrame u w) {v : Vec d} (hv : dot v v = 1) :
    ∑ i, w i * dot (u i) v * dot (u i) v = 1 := by rw [hF.iso, hv]

variable (hp : 1 ≤ p) (hp2 : p ≤ 2) (hF : IsFrame u w)
include hp hp2 hF

theorem decomp (i : Fin n) (v : Vec d) :
    ex p u w (fun x => phi p (dot (u i) x) * score p u w v x) = dot (u i) v * eta p u w i := by
  have hp0 : 0 < p := by linarith
  have hy : dot (u i) (v - dot (u i) v • u i) = 0 := by
    rw [dot_sub, dot_smul, hF.unit]; ring
  have h0 := ibp hp hp2 hF (u i) _ (phi p) (fun _ => 0) ∅ (good1_phi hp hp2) (good1_const 0)
    (Or.inl hy)
  rw [hy, zero_mul] at h0
  have g1 := Good.comp (good1_phi hp hp2) (u i)
  have g2 := g1.mul (good_score hp hp2 u w (v - dot (u i) v • u i))
  have g3 := (g1.mul (good_score hp hp2 u w (u i))).cmul (dot (u i) v)
  have := ex_add hp0 hF g2 g3
  rw [h0, zero_add, ex_cmul] at this
  rw [eta, ← this]
  exact ex_congr fun x => by rw [score_sub_smul]; ring

theorem fisher_le {L : ℝ} (hL : ∀ i, eta p u w i ≤ L) {v : Vec d} (hv : dot v v = 1) :
    ex p u w (fun x => score p u w v x * score p u w v x) ≤ L := by
  have hp0 : 0 < p := by linarith
  have g := fun i => ((Good.comp (good1_phi hp hp2) (u i)).mul (good_score hp hp2 u w v)).cmul
    (w i * dot (u i) v)
  calc ex p u w (fun x => score p u w v x * score p u w v x)
      = ex p u w (fun x => ∑ i, w i * dot (u i) v *
          (phi p (dot (u i) x) * score p u w v x)) := by
        refine ex_congr fun x => ?_
        nth_rw 1 [score]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, w i * dot (u i) v * dot (u i) v * eta p u w i := by
        rw [ex_sum hp0 hF _ g]
        exact Finset.sum_congr rfl fun i _ => by rw [ex_cmul, decomp hp hp2 hF]; ring
    _ ≤ ∑ i, w i * dot (u i) v * dot (u i) v * L := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) ?_
        rw [mul_assoc]; exact mul_nonneg (hF.pos i).le (mul_self_nonneg _)
    _ = L := by rw [← Finset.sum_mul, iso_sq hF hv, one_mul]

/-- Integration by parts in the rescaled coordinates `z = ⟨v,x⟩/r`, `h = r ⟨v,∇F⟩`. -/
theorem ibp_scaled {r : ℝ} (hr : 0 < r) {v : Vec d} (hv : dot v v = 1) {f f' : ℝ → ℝ}
    {S : Set ℝ} (hf : Good1 f) (hf' : Good1 f') (h : Piecewise f f' S) :
    ex p u w (fun x => f (dot v x / r) * (r * score p u w v x)) =
      ex p u w (fun x => f' (dot v x / r)) := by
  have := ibp hp hp2 hF v v _ _ _ (hf.scale r) ((hf'.scale r).cmul (1 / r)) (Or.inr (h.scale hr))
  rw [hv, one_mul, ex_cmul] at this
  have e : ex p u w (fun x => f (dot v x / r) * (r * score p u w v x)) =
      r * ex p u w (fun x => f (dot v x / r) * score p u w v x) := by
    rw [← ex_cmul]; exact ex_congr fun x => by ring
  rw [e, this, ← mul_assoc, mul_one_div_cancel hr.ne', one_mul]

/-- The self-consistency step in rescaled coordinates. -/
theorem self_consistent {r : ℝ} (hr : 0 < r) {v : Vec d} (hv : dot v v = 1)
    (hI : ex p u w (fun x => (r * score p u w v x) * (r * score p u w v x)) ≤ 1) :
    ex p u w (fun x => spow (p - 1) (dot v x / r) * (r * score p u w v x)) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ p - 1 := by linarith
  have hq1 : p - 1 ≤ 1 := by linarith
  have gs := (good_score hp hp2 u w v).cmul r
  have g1 := (good_scaled (good1_spow hq (by linarith)) r v).mul gs
  have g2 := (good_scaled (good1_chi hq hq1) r v).mul gs
  have g3 := good_scaled (good1_dchi hq hq1) r v
  have := ex_comb hp0 hF g1 g2 g3 (gs.mul gs) (Good.const 0)
    1 (-1) 1 0 ((1 - (p - 1)) / 2) 0 ((p - 1) + (1 - (p - 1)) / 2) fun x => by
      have h1 := bdd_amgm (h := r * score p u w v x) (resid_le hq hq1 (dot v x / r))
      have h2 := dchi_le hq hq1 (dot v x / r)
      linarith
  rw [ibp_scaled hp hp2 hF hr hv (good1_chi hq hq1) (good1_dchi hq hq1) (piecewise_chi _)] at this
  have := mul_le_mul_of_nonneg_left hI (show 0 ≤ (1 - (p - 1)) / 2 by linarith)
  linarith

/-- A scale `r` with `r² E⟨v,∇F⟩² ≤ 1` for all unit `v` and `p r^p ≥ 1`. -/
theorem exists_scale {v : Vec d} (hv : dot v v = 1) :
    ∃ r : ℝ, 0 < r ∧ 1 ≤ p * r ^ p ∧ ∀ v' : Vec d, dot v' v' = 1 →
      ex p u w (fun x => (r * score p u w v' x) * (r * score p u w v' x)) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := iso_sq hF hv
    simp at this
  obtain ⟨i, hi⟩ := Finite.exists_max (eta p u w)
  set L := eta p u w i with hLdef
  have hL : 0 < L := by
    by_contra hneg
    have hI := fisher_le hp hp2 hF hi hv
    have h1 := ibp hp hp2 hF v v _ _ _ good1_id (good1_const 1) (Or.inr piecewise_id)
    rw [hv, ex_const hp0 hF, one_mul] at h1
    set M := ex p u w (fun x => dot v x * dot v x) with hMdef
    have hM : 0 ≤ M := ex_nonneg fun x => mul_self_nonneg _
    have hM1 : 0 < M + 1 := by linarith
    have h2 := ex_amgm hp0 hF (Good.dot v) (good_score hp hp2 u w v) (1 / (M + 1))
    rw [h1, ← hMdef] at h2
    have h3 : (1 / (M + 1)) ^ 2 * M < 2 * (1 / (M + 1)) * 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      field_simp
      nlinarith
    linarith [not_lt.1 hneg]
  have hs : 0 < √L := sqrt_pos.2 hL
  set r := 1 / √L with hrdef
  have hr : 0 < r := by positivity
  have hrL : r * r * L = 1 := by
    rw [hrdef, div_mul_div_comm, mul_self_sqrt hL.le, one_mul, div_mul_cancel₀ _ hL.ne']
  have hscale : ∀ (f g : Vec d → ℝ), ex p u w (fun x => (r * f x) * (r * g x)) =
      r * r * ex p u w (fun x => f x * g x) := fun f g => by
    rw [← ex_cmul]; exact ex_congr fun x => by ring
  have hI : ∀ v' : Vec d, dot v' v' = 1 →
      ex p u w (fun x => (r * score p u w v' x) * (r * score p u w v' x)) ≤ 1 := fun v' hv' => by
    rw [hscale, ← hrL]
    exact mul_le_mul_of_nonneg_left (fisher_le hp hp2 hF hi hv') (by positivity)
  refine ⟨r, hr, ?_, hI⟩
  have hsc := self_consistent hp hp2 hF hr (hF.unit i) (hI _ (hF.unit i))
  have hrp : r * r ^ (p - 1) = r ^ p := by
    rw [mul_comm, ← rpow_add_one hr.ne', sub_add_cancel]
  have e : ex p u w (fun x => (r * phi p (dot (u i) x)) * (r * score p u w (u i) x)) =
      p * r ^ p * ex p u w (fun x => spow (p - 1) (dot (u i) x / r) *
        (r * score p u w (u i) x)) := by
    rw [← ex_cmul]
    refine ex_congr fun x => ?_
    have : spow (p - 1) (dot (u i) x) = r ^ (p - 1) * spow (p - 1) (dot (u i) x / r) := by
      rw [← spow_mul _ hr, mul_div_cancel₀ _ hr.ne']
    rw [phi, this, ← hrp]; ring
  rw [hscale] at e
  change r * r * L = _ at e
  rw [hrL] at e
  have hA : 0 ≤ p * r ^ p := mul_nonneg hp0.le (rpow_nonneg hr.le _)
  calc (1 : ℝ) = _ := e
    _ ≤ p * r ^ p * 1 := mul_le_mul_of_nonneg_left hsc hA
    _ = _ := mul_one _

theorem cov_bound {v : Vec d} (hv : dot v v = 1) :
    1 / p ≤ ex p u w (fun x => dot v x ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨r, hr, hA, hI⟩ := exists_scale hp hp2 hF hv
  have hI := hI v hv
  have h1 := ibp_scaled hp hp2 hF hr hv good1_id (good1_const 1) piecewise_id
  rw [ex_const hp0 hF] at h1
  have h2 := ex_amgm hp0 hF (good_scaled good1_id r v) ((good_score hp hp2 u w v).cmul r) 1
  rw [h1] at h2
  have e : ex p u w (fun x => dot v x ^ 2) =
      r ^ 2 * ex p u w (fun x => dot v x / r * (dot v x / r)) := by
    rw [← ex_cmul]; exact ex_congr fun x => by field_simp
  have hM : r ^ 2 ≤ ex p u w (fun x => dot v x ^ 2) := by
    rw [e]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  have e2 : (r ^ 2) ^ (p / 2) = r ^ p := by
    rw [← rpow_two, ← rpow_mul hr.le]; congr 1; ring
  rw [div_le_iff₀ hp0, mul_comm]
  exact hA.trans (mul_le_mul_of_nonneg_left
    (e2 ▸ rpow_le_rpow (by positivity) hM (by positivity)) hp0.le)

/-- Transfer a certificate in rescaled coordinates to a lower bound on `p E|⟨v,g⟩|^p`.
`α ≤ β |z|^p + γ h² + (f'(z) - f(z) h)` pointwise gives `(α - γ)/β`. -/
theorem moment_of_cert {v : Vec d} (hv : dot v v = 1) {f f' : ℝ → ℝ} {S : Set ℝ}
    (hf : Good1 f) (hf' : Good1 f') (h : Piecewise f f' S) {α β γ : ℝ} (hβ : 0 < β)
    (hγ : 0 ≤ γ)
    (cert : ∀ z s : ℝ, α ≤ β * |z| ^ p + γ * (s * s) + (f' z - f z * s)) :
    (α - γ) / β ≤ p * ex p u w (fun x => |dot v x| ^ p) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨r, hr, hA, hI⟩ := exists_scale hp hp2 hF hv
  have hI := hI v hv
  have gs := (good_score hp hp2 u w v).cmul r
  have g1 := (good_scaled hf r v).mul gs
  have g2 := good_scaled hf' r v
  have g3 := good_scaled (good1_abspow hp0.le hp2) r v
  have := ex_comb hp0 hF g1 g2 (Good.const 0) g3 (gs.mul gs) 1 (-1) 0 α β γ 0
    fun x => by have := cert (dot v x / r) (r * score p u w v x); linarith
  rw [ibp_scaled hp hp2 hF hr hv hf hf' h] at this
  have := mul_le_mul_of_nonneg_left hI hγ
  set μ := ex p u w (fun x => |dot v x / r| ^ p)
  have hμ : (α - γ) / β ≤ μ := by rw [div_le_iff₀ hβ]; linarith
  have hμ0 : 0 ≤ μ := ex_nonneg fun x => rpow_nonneg (abs_nonneg _) _
  have e : ex p u w (fun x => |dot v x| ^ p) = r ^ p * μ := by
    simp only [μ]
    rw [← ex_cmul]
    refine ex_congr fun x => ?_
    rw [← mul_rpow hr.le (abs_nonneg _), abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne']
  rw [e, ← mul_assoc]
  exact hμ.trans (le_mul_of_one_le_left hμ0 hA)

end Main

theorem sq_le_rpow {z p : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hp : 0 < p) (hp2 : p ≤ 2) :
    z ^ 2 ≤ z ^ p := by
  rcases hz.eq_or_lt with rfl | hz
  · simp [zero_rpow hp.ne']
  · simpa using rpow_le_rpow_of_exponent_ge hz hz1 hp2

theorem clip_cert {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (z s : ℝ) :
    (1 : ℝ) ≤ 3 / 2 * |z| ^ p + 1 / 2 * (s * s) + (dclip z - clip z * s) := by
  rcases lt_or_ge |z| 1 with h | h
  · rw [dclip_in h, clip_in h.le]
    have := sq_le_rpow (abs_nonneg z) h.le hp hp2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (z - s), sq_nonneg z]
  · rw [dclip_out h]
    have := one_le_rpow h hp.le
    have := bdd_amgm (h := s) (abs_clip_le z)
    linarith

end GibbsLewis.LowerAux
