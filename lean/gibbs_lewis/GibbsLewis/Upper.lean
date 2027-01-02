import GibbsLewis.Mixture
import GibbsLewis.Gauss

/-!
# The upper bound (Sections 2.1–2.3)

We represent `exp (-F x)` as a mixture of Gaussians with random precisions `s ~ Measure.pi ν`
and work with unnormalized integrals. The closing step linearizes around the target variance
`W` with `p (p+1) κ_p / 3 * W^(p/2) = 1`, which gives `E R_v ≤ (p/2) W + (1 - p/2) ∑ i, w i ⟨u i, v⟩² E β_i`.
Maximizing over the rows `u i` then yields `E R_v ≤ W`.
-/

namespace GibbsLewis

open MeasureTheory Real

variable {n d : ℕ}

namespace UpperAux

open MeasureTheory Real Function
open scoped ENNReal

variable {n d : ℕ}

/-! ### Product measures -/

section Prod

variable (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]

/-- Resampling one coordinate of a product probability measure preserves it. -/
theorem resample_preserving (i : Fin n) :
    MeasurePreserving (fun z : (Fin n → ℝ) × ℝ => update z.1 i z.2)
      ((Measure.pi ν).prod (ν i)) (Measure.pi ν) := by
  have hm : Measurable (fun z : (Fin n → ℝ) × ℝ => update z.1 i z.2) := measurable_update'
  refine ⟨hm, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have hpre : (fun z : (Fin n → ℝ) × ℝ => update z.1 i z.2) ⁻¹' Set.univ.pi S =
      Set.univ.pi (update S i Set.univ) ×ˢ S i := by
    ext ⟨s, r⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => ν j (S j)) (Finset.mem_univ i)]
  simp only [update_self, measure_univ, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem lintegral_resample (i : Fin n) {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂Measure.pi ν = ∫⁻ s, ∫⁻ r, g (update s i r) ∂ν i ∂Measure.pi ν := by
  have hmp := resample_preserving ν i
  conv_lhs => rw [← hmp.map_eq]
  rw [lintegral_map hg hmp.measurable]
  exact lintegral_prod _ (hg.comp hmp.measurable).aemeasurable

/-- Two-variable form: integrals agree if they agree after resampling coordinate `i`. -/
theorem lintegral_resample_congr (i : Fin n) {F G : (Fin n → ℝ) → Vec d → ℝ≥0∞}
    (hF : Measurable (uncurry F)) (hG : Measurable (uncurry G))
    (h : ∀ s x, ∫⁻ r, F (update s i r) x ∂ν i = ∫⁻ r, G (update s i r) x ∂ν i) :
    ∫⁻ s, ∫⁻ x, F s x ∂volume ∂Measure.pi ν = ∫⁻ s, ∫⁻ x, G s x ∂volume ∂Measure.pi ν := by
  rw [lintegral_resample ν i (Measurable.lintegral_prod_right hF),
    lintegral_resample ν i (Measurable.lintegral_prod_right hG)]
  refine lintegral_congr fun s => ?_
  have hm : ∀ {H : (Fin n → ℝ) → Vec d → ℝ≥0∞}, Measurable (uncurry H) →
      Measurable (uncurry fun r x => H (update s i r) x) := fun hH =>
    hH.comp (((measurable_update s).comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (hm hF).aemeasurable,
    lintegral_lintegral_swap (hm hG).aemeasurable]
  exact lintegral_congr fun x => h s x

theorem lintegral_pi_prod (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (S : Finset (Fin n)) :
    ∫⁻ s, ∏ i ∈ S, f i (s i) ∂Measure.pi ν = ∏ i ∈ S, ∫⁻ r, f i r ∂ν i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hm : Measurable fun s : Fin n → ℝ => ∏ j ∈ S, f j (s j) :=
      Finset.measurable_fun_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
    simp only [Finset.prod_insert hi]
    rw [lintegral_resample ν i (g := fun s => f i (s i) * ∏ j ∈ S, f j (s j))
      (((hf i).comp (measurable_pi_apply i)).mul hm), ← ih, ← lintegral_const_mul _ hm]
    refine lintegral_congr fun s => ?_
    have : ∀ r, ∏ j ∈ S, f j (update s i r j) = ∏ j ∈ S, f j (s j) := fun r =>
      Finset.prod_congr rfl fun j hj => by
        rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    simp only [this, update_self]
    exact lintegral_mul_const _ (hf i)

end Prod

/-! ### Weighted integrals -/

section Weighted

variable {α : Type*} [MeasurableSpace α] (P : Measure α) (Z : α → ℝ≥0∞)

/-- The integral of `g` against the measure with density `Z` relative to `P`. -/
noncomputable def wint (g : α → ℝ) : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (g s) * Z s ∂P

theorem wint_congr {g h : α → ℝ} (H : ∀ᵐ s ∂P, g s = h s) : wint P Z g = wint P Z h :=
  lintegral_congr_ae (H.mono fun s hs => by simp only [hs])

theorem wint_const_mul {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) :
    wint P Z (fun s => c * g s) = ENNReal.ofReal c * wint P Z g := by
  unfold wint
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul hc, mul_assoc]

theorem wint_sum {ι : Type*} (S : Finset ι) (g : ι → α → ℝ) (hZ : Measurable Z)
    (hg : ∀ i, Measurable (g i)) (h0 : ∀ᵐ s ∂P, ∀ i ∈ S, 0 ≤ g i s) :
    wint P Z (fun s => ∑ i ∈ S, g i s) = ∑ i ∈ S, wint P Z (g i) := by
  unfold wint
  rw [← lintegral_finsetSum (f := fun i s => ENNReal.ofReal (g i s) * Z s) _
    fun i _ => (hg i).ennreal_ofReal.mul hZ]
  refine lintegral_congr_ae (h0.mono fun s hs => ?_)
  simp only [ENNReal.ofReal_sum_of_nonneg hs, Finset.sum_mul]

/-- Integrate a pointwise bound by an affine combination. -/
theorem wint_le {ι : Type*} (S : Finset ι) (hZ : Measurable Z) (hZt : ∫⁻ s, Z s ∂P ≠ ∞)
    (A : ℝ) (hA : 0 ≤ A) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (g : ι → α → ℝ)
    (hg : ∀ i, Measurable (g i)) (hgt : ∀ i ∈ S, wint P Z (g i) ≠ ∞) (f : α → ℝ)
    (H : ∀ᵐ s ∂P, (∀ i ∈ S, 0 ≤ g i s) ∧ f s ≤ A + ∑ i ∈ S, c i * g i s) :
    (wint P Z f).toReal ≤ A * (∫⁻ s, Z s ∂P).toReal + ∑ i ∈ S, c i * (wint P Z (g i)).toReal := by
  have h1 : wint P Z f ≤ ENNReal.ofReal A * (∫⁻ s, Z s ∂P) +
      ∑ i ∈ S, ENNReal.ofReal (c i) * wint P Z (g i) := by
    have h2 : ∑ i ∈ S, ENNReal.ofReal (c i) * wint P Z (g i) =
        wint P Z (fun s => ∑ i ∈ S, c i * g i s) := by
      rw [wint_sum P Z S (fun i s => c i * g i s) hZ (fun i => (hg i).const_mul _)
        (H.mono fun s hs i hi => mul_nonneg (hc i) (hs.1 i hi))]
      exact Finset.sum_congr rfl fun i _ => (wint_const_mul P Z (hc i) _).symm
    rw [h2, ← lintegral_const_mul _ hZ]
    unfold wint
    rw [← lintegral_add_left (hZ.const_mul _)]
    refine lintegral_mono_ae (H.mono fun s hs => ?_)
    have h0 : ∀ i ∈ S, 0 ≤ c i * g i s := fun i hi => mul_nonneg (hc i) (hs.1 i hi)
    rw [← add_mul, ← ENNReal.ofReal_add hA (Finset.sum_nonneg h0)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hs.2) _
  have hA' : ENNReal.ofReal A * (∫⁻ s, Z s ∂P) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZt
  have hc' : ∀ i ∈ S, ENNReal.ofReal (c i) * wint P Z (g i) ≠ ∞ := fun i hi =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hgt i hi)
  have hs' : ∑ i ∈ S, ENNReal.ofReal (c i) * wint P Z (g i) ≠ ∞ :=
    (ENNReal.sum_lt_top.2 fun i hi => (hc' i hi).lt_top).ne
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA', hs'⟩) h1
  rw [ENNReal.toReal_add hA' hs', ENNReal.toReal_sum hc', ENNReal.toReal_ofReal_mul _ _ hA] at this
  refine this.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal_mul _ _ (hc i)

end Weighted

/-! ### Elementary facts about `dot` and `gdens` -/

theorem continuous_dot (a : Vec d) : Continuous fun x => dot a x := by
  unfold dot; fun_prop

theorem measurable_dot (a : Vec d) : Measurable fun x => dot a x :=
  (continuous_dot a).measurable

theorem dot_self_nonneg (x : Vec d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The integrand `|⟨a, x⟩|^r`. -/
noncomputable def mom (a : Vec d) (r : ℝ) (x : Vec d) : ℝ := |dot a x| ^ r

theorem mom_nonneg (a : Vec d) (r : ℝ) (x : Vec d) : 0 ≤ mom a r x :=
  rpow_nonneg (abs_nonneg _) _

theorem measurable_mom (a : Vec d) (r : ℝ) : Measurable (mom a r) :=
  (continuous_abs.measurable.comp (measurable_dot a)).pow_const r

theorem abs_dot_le (a x : Vec d) : |dot a x| ≤ (∑ k, |a k|) * (1 + dot x x) := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : x k * x k ≤ dot x x :=
    Finset.single_le_sum (f := fun k => x k * x k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h2 : |x k| ≤ 1 + x k * x k := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x k - 1), sq_nonneg (x k + 1)]
  linarith

theorem mom_bound (a : Vec d) {r : ℝ} (hr : 0 ≤ r) (hr4 : r ≤ 4) (x : Vec d) :
    |mom a r x| ≤ (1 + ∑ k, |a k|) ^ 4 * (1 + dot x x) ^ 4 := by
  rw [abs_of_nonneg (mom_nonneg a r x), ← mul_pow]
  have hA : 0 ≤ ∑ k, |a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX := dot_self_nonneg x
  have hM : 1 ≤ (1 + ∑ k, |a k|) * (1 + dot x x) := by nlinarith
  have hle : |dot a x| ≤ (1 + ∑ k, |a k|) * (1 + dot x x) :=
    (abs_dot_le a x).trans (by nlinarith)
  calc mom a r x ≤ ((1 + ∑ k, |a k|) * (1 + dot x x)) ^ r := rpow_le_rpow (abs_nonneg _) hle hr
    _ ≤ ((1 + ∑ k, |a k|) * (1 + dot x x)) ^ (4 : ℝ) := rpow_le_rpow_of_exponent_le hM hr4
    _ = _ := by norm_cast

theorem gdens_pos (u : Fin n → Vec d) (s : Fin n → ℝ) (x : Vec d) : 0 < gdens u s x :=
  exp_pos _

theorem continuous_gdens (u : Fin n → Vec d) :
    Continuous fun z : (Fin n → ℝ) × Vec d => gdens u z.1 z.2 := by
  unfold gdens dot; fun_prop

theorem measurable_gdens (u : Fin n → Vec d) :
    Measurable fun z : (Fin n → ℝ) × Vec d => gdens u z.1 z.2 :=
  (continuous_gdens u).measurable

theorem gdens_eq_prod (u : Fin n → Vec d) (s : Fin n → ℝ) (x : Vec d) :
    gdens u s x = ∏ i, exp (-(s i * dot (u i) x ^ 2 / 2)) := by
  rw [gdens, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gdens_update (u : Fin n → Vec d) (s : Fin n → ℝ) (i : Fin n) (r : ℝ) (x : Vec d) :
    gdens u (update s i r) x = exp (-(r * dot (u i) x ^ 2 / 2)) * gdens u (update s i 0) x := by
  rw [gdens_eq_prod, gdens_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [update_self, zero_mul, zero_div, neg_zero, exp_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)]

/-! ### Lebesgue versions of the Gaussian integrals -/

/-- `gint` as a lower Lebesgue integral. -/
noncomputable def lint (u : Fin n → Vec d) (s : Fin n → ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x * gdens u s x)

theorem measurable_lint_aux (u : Fin n → Vec d) {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable (uncurry fun s x => ENNReal.ofReal (f x * gdens u s x)) :=
  ((hf.comp measurable_snd).mul (measurable_gdens u)).ennreal_ofReal

theorem measurable_lint (u : Fin n → Vec d) {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable fun s => lint u s f :=
  Measurable.lintegral_prod_right (measurable_lint_aux u hf)

/-- The mass of the Gaussian component `s`. -/
noncomputable def mass (u : Fin n → Vec d) (s : Fin n → ℝ) : ℝ≥0∞ := lint u s fun _ => 1

theorem measurable_mass (u : Fin n → Vec d) : Measurable (mass u) :=
  measurable_lint u measurable_const

theorem lint_eq (u : Fin n → Vec d) (s : Fin n → ℝ) {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable fun x => f x * gdens u s x) :
    lint u s f = ENNReal.ofReal (gint u s f) :=
  (ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => mul_nonneg (hf x) (gdens_pos u s x).le)).symm

theorem gaussMoment_pos {r : ℝ} (hr : 0 < r) : 0 < gaussMoment r := by
  unfold gaussMoment
  have := Gamma_pos_of_pos (show 0 < (r + 1) / 2 by linarith)
  positivity

section Gauss

variable {u : Fin n → Vec d} {w : Fin n → ℝ} {s : Fin n → ℝ}

theorem mass_eq (hF : IsFrame u w) (hs : ∀ i, 0 < s i) :
    mass u s = ENNReal.ofReal (gint u s fun _ => 1) :=
  lint_eq u s (fun _ => zero_le_one) (Integrable.of_integral_ne_zero (gint_one_pos hF hs).ne')

theorem lint_mom (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (a : Vec d) {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 4) :
    lint u s (mom a r) =
      ENNReal.ofReal (gcov u s a a ^ (r / 2) * gaussMoment r) * mass u s := by
  have hi : Integrable fun x => mom a r x * gdens u s x :=
    integrable_gint hF hs _ (measurable_mom a r) _ 4 (mom_bound a hr.le hr4)
  rw [lint_eq u s (mom_nonneg a r) hi, mass_eq hF hs, mul_comm,
    ← ENNReal.ofReal_mul (gint_one_pos hF hs).le]
  exact congrArg _ (gint_moment hF hs a r hr)

theorem gcov_self_nonneg (hF : IsFrame u w) (hs : ∀ i, 0 < s i) (v : Vec d) :
    0 ≤ gcov u s v v := by
  rw [gcov_energy hF hs]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hs i).le (sq_nonneg _)

end Gauss

/-! ### The mixture -/

/-- Standing hypotheses. -/
structure Ctx (p : ℝ) (u : Fin n → Vec d) (w : Fin n → ℝ) (ν : Fin n → Measure ℝ) : Prop where
  hp : 0 < p
  hp2 : p < 2
  hF : IsFrame u w
  hν : ∀ i, IsMixingLaw p (w i) (ν i)

namespace Ctx

variable {p : ℝ} {u : Fin n → Vec d} {w : Fin n → ℝ} {ν : Fin n → Measure ℝ}

theorem prob (C : Ctx p u w ν) : ∀ i, IsProbabilityMeasure (ν i) := fun i => (C.hν i).prob

theorem ae_pos (C : Ctx p u w ν) : ∀ᵐ s ∂Measure.pi ν, ∀ i, 0 < s i := by
  have := C.prob
  exact ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := ν) (i := i)).eventually (C.hν i).pos

theorem lintegral_gdens (C : Ctx p u w ν) (x : Vec d) :
    ∫⁻ s, ENNReal.ofReal (gdens u s x) ∂Measure.pi ν =
      ENNReal.ofReal (exp (-frameEnergy p u w x)) := by
  have := C.prob
  have h1 : ∀ s, ENNReal.ofReal (gdens u s x) =
      ∏ i, ENNReal.ofReal (exp (-(s i * dot (u i) x ^ 2 / 2))) := fun s => by
    rw [gdens_eq_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  simp only [h1]
  rw [lintegral_pi_prod ν (fun i r => ENNReal.ofReal (exp (-(r * dot (u i) x ^ 2 / 2))))
    (fun i => by fun_prop)]
  simp only [fun i => (C.hν i).laplace]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← Real.exp_sum, frameEnergy,
    Finset.sum_neg_distrib]

theorem lintegral_lint (C : Ctx p u w ν) {f : Vec d → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ s, lint u s f ∂Measure.pi ν =
      ∫⁻ x, ENNReal.ofReal (f x * exp (-frameEnergy p u w x)) := by
  have := C.prob
  unfold lint
  rw [lintegral_lintegral_swap (measurable_lint_aux u hf).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [ENNReal.ofReal_mul (hf0 x)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, C.lintegral_gdens]

theorem total_mass (C : Ctx p u w ν) :
    ∫⁻ s, mass u s ∂Measure.pi ν = ENNReal.ofReal (∫ x, exp (-frameEnergy p u w x)) := by
  unfold mass
  rw [C.lintegral_lint measurable_const fun _ => zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_frame p C.hp C.hF)
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
  simp only [one_mul]

theorem total_mass_ne_top (C : Ctx p u w ν) : ∫⁻ s, mass u s ∂Measure.pi ν ≠ ∞ := by
  rw [C.total_mass]; exact ENNReal.ofReal_ne_top

theorem wint_mom (C : Ctx p u w ν) (a : Vec d) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 4) :
    wint (Measure.pi ν) (mass u) (fun s => gcov u s a a ^ (r / 2) * gaussMoment r) =
      ENNReal.ofReal (∫ x, mom a r x * exp (-frameEnergy p u w x)) := by
  have hi := integrable_frame_mul p C.hp C.hF _ (measurable_mom a r) _ 4 (mom_bound a hr.le hr4)
  rw [ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => mul_nonneg (mom_nonneg a r x) (exp_pos _).le),
    ← C.lintegral_lint (measurable_mom a r) (mom_nonneg a r)]
  exact lintegral_congr_ae (C.ae_pos.mono fun s hs => (lint_mom C.hF hs a hr hr4).symm)

theorem wint_cov_ne_top (C : Ctx p u w ν) (a : Vec d) :
    wint (Measure.pi ν) (mass u) (fun s => gcov u s a a) ≠ ∞ := by
  have : wint (Measure.pi ν) (mass u) (fun s => gcov u s a a) =
      wint (Measure.pi ν) (mass u) (fun s => gcov u s a a ^ ((2 : ℝ) / 2) * gaussMoment 2) := by
    congr 1; funext s; rw [gaussMoment_two]; norm_num
  rw [this, C.wint_mom a two_pos (by norm_num)]
  exact ENNReal.ofReal_ne_top

end Ctx

/-! ### The per-row identity -/

/-- The regression coefficient of `⟨v, g⟩` on `⟨u i, g⟩`, computed at `s i = 1`. -/
noncomputable def theta (u : Fin n → Vec d) (i : Fin n) (v : Vec d) (s : Fin n → ℝ) : ℝ :=
  gcov u (update s i 1) (u i) v / gcov u (update s i 1) (u i) (u i)

theorem measurable_theta (u : Fin n → Vec d) (i : Fin n) (v : Vec d) :
    Measurable (theta u i v) :=
  have h : Measurable fun s : Fin n → ℝ => update s i 1 := measurable_update_left
  ((measurable_gcov u (u i) v).comp h).div ((measurable_gcov u (u i) (u i)).comp h)

theorem theta_update (u : Fin n → Vec d) (i : Fin n) (v : Vec d) (s : Fin n → ℝ) (r : ℝ) :
    theta u i v (update s i r) = theta u i v s := by
  simp only [theta, update_idem]

theorem theta_eq {u : Fin n → Vec d} {w : Fin n → ℝ} {s : Fin n → ℝ} (hF : IsFrame u w)
    (hs : ∀ i, 0 < s i) (i : Fin n) (v : Vec d) :
    theta u i v s = gcov u s (u i) v / gcov u s (u i) (u i) :=
  gcov_ratio_update hF hs i v 1 one_pos

/-- `s i γ i ²`. -/
noncomputable def rowE (u : Fin n → Vec d) (i : Fin n) (v : Vec d) (s : Fin n → ℝ) : ℝ :=
  s i * gcov u s (u i) v ^ 2

/-- `γ i ² β i ^ (p/2 - 1)`. -/
noncomputable def rowPhi (p : ℝ) (u : Fin n → Vec d) (i : Fin n) (v : Vec d)
    (s : Fin n → ℝ) : ℝ :=
  (gcov u s (u i) v / gcov u s (u i) (u i)) ^ 2 * gcov u s (u i) (u i) ^ ((p + 2) / 2)

theorem measurable_rowE (u : Fin n → Vec d) (i : Fin n) (v : Vec d) :
    Measurable (rowE u i v) :=
  (measurable_pi_apply i).mul ((measurable_gcov u (u i) v).pow_const 2)

theorem measurable_rowPhi (p : ℝ) (u : Fin n → Vec d) (i : Fin n) (v : Vec d) :
    Measurable (rowPhi p u i v) :=
  (((measurable_gcov u (u i) v).div (measurable_gcov u (u i) (u i))).pow_const 2).mul
    ((measurable_gcov u (u i) (u i)).pow_const _)

theorem rowPhi_nonneg (p : ℝ) (u : Fin n → Vec d) (i : Fin n) (v : Vec d) {s : Fin n → ℝ}
    (h : 0 ≤ gcov u s (u i) (u i)) : 0 ≤ rowPhi p u i v s :=
  mul_nonneg (sq_nonneg _) (rpow_nonneg h _)

/-- The constant `p (p+1) κ_p / 3`. -/
noncomputable def cst (p : ℝ) : ℝ := p * (p + 1) * gaussMoment p / 3

theorem cst_pos {p : ℝ} (hp : 0 < p) : 0 < cst p := by
  have := gaussMoment_pos hp
  unfold cst; positivity

theorem abs_rpow_four (t : ℝ) : |t| ^ (4 : ℝ) = t ^ 2 * t ^ 2 := by
  rw [rpow_ofNat, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring

theorem abs_rpow_add_two (t : ℝ) {p : ℝ} (hp : 0 < p) : |t| ^ (p + 2) = |t| ^ p * t ^ 2 := by
  rw [rpow_add' (abs_nonneg t) (by linarith), rpow_two, sq_abs]

/-- Conditioning on `x` and the other coordinates. -/
theorem inner_identity {p w : ℝ} (hp : 0 < p) (hw : 0 < w) {ν : Measure ℝ}
    (hν : IsMixingLaw p w ν) (u : Fin n → Vec d) (i : Fin n) (s : Fin n → ℝ) (x : Vec d) :
    ∫⁻ r, ENNReal.ofReal (r * (mom (u i) 4 x * gdens u (update s i r) x)) ∂ν =
      ∫⁻ r, ENNReal.ofReal (p * w * (mom (u i) (p + 2) x * gdens u (update s i r) x)) ∂ν := by
  set t := dot (u i) x with ht
  set G := gdens u (update s i 0) x with hG
  have hG0 : 0 ≤ G := (gdens_pos _ _ _).le
  have h4 : mom (u i) 4 x = t ^ 2 * t ^ 2 := abs_rpow_four t
  have h2 : mom (u i) (p + 2) x = |t| ^ p * t ^ 2 := abs_rpow_add_two t hp
  have hgd : ∀ r, gdens u (update s i r) x = exp (-(r * t ^ 2 / 2)) * G := fun r =>
    gdens_update u s i r x
  have c1 : 0 ≤ t ^ 2 * G := by positivity
  have c2 : 0 ≤ p * w * (|t| ^ p * t ^ 2) * G := by
    have := rpow_nonneg (abs_nonneg t) p; positivity
  have e1 : ∀ r, ENNReal.ofReal (r * (mom (u i) 4 x * gdens u (update s i r) x)) =
      ENNReal.ofReal (t ^ 2 * G) * ENNReal.ofReal (r * t ^ 2 * exp (-(r * t ^ 2 / 2))) :=
    fun r => by
      rw [← ENNReal.ofReal_mul c1, h4, hgd]; congr 1; ring
  have e2 : ∀ r, ENNReal.ofReal (p * w * (mom (u i) (p + 2) x * gdens u (update s i r) x)) =
      ENNReal.ofReal (p * w * (|t| ^ p * t ^ 2) * G) *
        ENNReal.ofReal (exp (-(r * t ^ 2 / 2))) :=
    fun r => by
      rw [← ENNReal.ofReal_mul c2, h2, hgd]; congr 1; ring
  simp only [e1, e2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hν.mean, hν.laplace,
    ← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul c2]
  congr 1; ring

namespace Ctx

variable {p : ℝ} {u : Fin n → Vec d} {w : Fin n → ℝ} {ν : Fin n → Measure ℝ}

/-- `E[s i γ i ²] = cst p * w i * E[γ i ² β i ^ (p/2 - 1)]`. -/
theorem row_identity (C : Ctx p u w ν) (i : Fin n) (v : Vec d) :
    wint (Measure.pi ν) (mass u) (rowE u i v) =
      ENNReal.ofReal (cst p * w i) * wint (Measure.pi ν) (mass u) (rowPhi p u i v) := by
  have := C.prob
  have hp := C.hp
  have hp2 := C.hp2
  have hw := C.hF.pos i
  have hθ := measurable_theta u i v
  let F : (Fin n → ℝ) → Vec d → ℝ≥0∞ := fun s x =>
    ENNReal.ofReal (theta u i v s ^ 2) *
      ENNReal.ofReal (s i * (mom (u i) 4 x * gdens u s x))
  let G : (Fin n → ℝ) → Vec d → ℝ≥0∞ := fun s x =>
    ENNReal.ofReal (theta u i v s ^ 2) *
      ENNReal.ofReal (p * w i * (mom (u i) (p + 2) x * gdens u s x))
  have mθ : Measurable fun z : (Fin n → ℝ) × Vec d => ENNReal.ofReal (theta u i v z.1 ^ 2) :=
    ((hθ.comp measurable_fst).pow_const 2).ennreal_ofReal
  have mF : Measurable (uncurry F) :=
    mθ.mul ((((measurable_pi_apply i).comp measurable_fst).mul
      (((measurable_mom (u i) 4).comp measurable_snd).mul (measurable_gdens u))).ennreal_ofReal)
  have mG : Measurable (uncurry G) :=
    mθ.mul (((((measurable_mom (u i) (p + 2)).comp measurable_snd).mul
      (measurable_gdens u)).const_mul _).ennreal_ofReal)
  have hmid : ∫⁻ s, ∫⁻ x, F s x ∂volume ∂Measure.pi ν =
      ∫⁻ s, ∫⁻ x, G s x ∂volume ∂Measure.pi ν := by
    refine lintegral_resample_congr ν i mF mG fun s x => ?_
    simp only [F, G, theta_update, update_self]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      inner_identity hp hw (C.hν i) u i s x]
  have hsplit : ∀ (c : ℝ), 0 ≤ c → ∀ (k r : ℝ) (s : Fin n → ℝ), 0 ≤ k →
      ∫⁻ x, ENNReal.ofReal c * ENNReal.ofReal (k * (mom (u i) r x * gdens u s x)) =
        ENNReal.ofReal (c * k) * lint u s (mom (u i) r) := by
    intro c hc k r s hk
    simp only [← mul_assoc (ENNReal.ofReal c), ← ENNReal.ofReal_mul hc,
      ENNReal.ofReal_mul hk]
    rw [lint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hL : ENNReal.ofReal 3 * wint (Measure.pi ν) (mass u) (rowE u i v) =
      ∫⁻ s, ∫⁻ x, F s x ∂volume ∂Measure.pi ν := by
    rw [← wint_const_mul _ _ (by norm_num)]
    refine lintegral_congr_ae (C.ae_pos.mono fun s hs => ?_)
    simp only [F]
    rw [hsplit _ (sq_nonneg _) _ _ _ (hs i).le, lint_mom C.hF hs _ (by norm_num) le_rfl,
      ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hs i).le),
      theta_eq C.hF hs, gaussMoment_four]
    congr 2
    have hb := (gcov_pos C.hF hs i).ne'
    rw [show (4 : ℝ) / 2 = 2 by norm_num, rpow_two, rowE]
    field_simp
  have hR : ∫⁻ s, ∫⁻ x, G s x ∂volume ∂Measure.pi ν =
      ENNReal.ofReal 3 * (ENNReal.ofReal (cst p * w i) *
        wint (Measure.pi ν) (mass u) (rowPhi p u i v)) := by
    rw [← wint_const_mul _ _ (mul_pos (cst_pos hp) hw).le, ← wint_const_mul _ _ (by norm_num)]
    refine lintegral_congr_ae (C.ae_pos.mono fun s hs => ?_)
    simp only [G]
    have hpw : 0 ≤ p * w i := (mul_pos hp hw).le
    rw [hsplit _ (sq_nonneg _) _ _ _ hpw,
      lint_mom C.hF hs _ (by linarith) (by linarith),
      ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hpw),
      theta_eq C.hF hs, gaussMoment_add_two p (by linarith), rowPhi, cst]
    congr 2
    ring
  exact (ENNReal.mul_right_inj (by simp) ENNReal.ofReal_ne_top).1 (hL.trans (hmid.trans hR))

end Ctx

/-! ### Pointwise inequalities -/

/-- Young-type bound for one row. -/
theorem row_amgm {c X β γ a : ℝ} (hc : 0 < c) (hX : 0 < X) (hβ : 0 < β) :
    2 * (a * γ) ≤ c * (γ ^ 2 * X / β) + a ^ 2 * (c⁻¹ * (β / X)) := by
  have h : c * (γ ^ 2 * X / β) + a ^ 2 * (c⁻¹ * (β / X)) - 2 * (a * γ) =
      (c * γ * X - a * β) ^ 2 / (c * β * X) := by
    field_simp; ring
  have : 0 ≤ (c * γ * X - a * β) ^ 2 / (c * β * X) := by positivity
  linarith

/-- The target variance `W`, with `cst p * W ^ (p/2) = 1`. -/
noncomputable def target (p : ℝ) : ℝ := (cst p)⁻¹ ^ (p / 2)⁻¹

theorem target_pos {p : ℝ} (hp : 0 < p) : 0 < target p :=
  rpow_pos_of_pos (inv_pos.2 (cst_pos hp)) _

theorem target_rpow {p : ℝ} (hp : 0 < p) : target p ^ (p / 2) = (cst p)⁻¹ :=
  rpow_inv_rpow (inv_pos.2 (cst_pos hp)).le (by positivity)

theorem row_bound {p β γ a : ℝ} (hp : 0 < p) (hp2 : p < 2) (hβ : 0 < β) :
    2 * (a * γ) ≤ cst p * ((γ / β) ^ 2 * β ^ ((p + 2) / 2)) +
      a ^ 2 * (p / 2 * target p + (1 - p / 2) * β) := by
  have hc := cst_pos hp
  have hW := target_pos hp
  have hX := rpow_pos_of_pos hβ (p / 2)
  have h1 : (γ / β) ^ 2 * β ^ ((p + 2) / 2) = γ ^ 2 * β ^ (p / 2) / β := by
    rw [show (p + 2) / 2 = p / 2 + 1 by ring, rpow_add hβ, rpow_one]
    field_simp
  have h2 : (cst p)⁻¹ * (β / β ^ (p / 2)) ≤ p / 2 * target p + (1 - p / 2) * β := by
    have := geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := 1 - p / 2)
      (by linarith) (by linarith) hW.le hβ.le (by ring)
    rwa [target_rpow hp, rpow_sub hβ, rpow_one] at this
  rw [h1]
  exact (row_amgm hc hX hβ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (sq_nonneg a)))

theorem tangent_bound {p R : ℝ} (hp : 0 < p) (hp2 : p < 2) (hR : 0 ≤ R) :
    R ^ (p / 2) ≤ (1 - p / 2) * (cst p)⁻¹ + p / 2 * (cst p)⁻¹ / target p * R := by
  have hc := cst_pos hp
  have hW := target_pos hp
  have h := geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := 1 - p / 2)
      (by linarith) (by linarith) hR hW.le (by ring)
  rw [rpow_sub hW, rpow_one, target_rpow hp] at h
  have hk : 0 < (cst p)⁻¹ := inv_pos.2 hc
  calc R ^ (p / 2) = (cst p)⁻¹ / target p * (R ^ (p / 2) * (target p / (cst p)⁻¹)) := by
        field_simp
    _ ≤ (cst p)⁻¹ / target p * (p / 2 * R + (1 - p / 2) * target p) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring

/-! ### Closing -/

theorem frame_sum {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w) {v : Vec d}
    (hv : dot v v = 1) : ∑ i, w i * dot (u i) v ^ 2 = 1 := by
  rw [← hv, ← hF.iso v v]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem avg_le {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w) {v : Vec d}
    (hv : dot v v = 1) {b : Fin n → ℝ} {M : ℝ} (hb : ∀ i, b i ≤ M) :
    ∑ i, w i * dot (u i) v ^ 2 * b i ≤ M := by
  calc ∑ i, w i * dot (u i) v ^ 2 * b i ≤ ∑ i, w i * dot (u i) v ^ 2 * M :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hb i) (mul_nonneg (hF.pos i).le (sq_nonneg _))
    _ = M := by rw [← Finset.sum_mul, frame_sum hF hv, one_mul]

/-- Self-consistency: it suffices to maximize over the rows. -/
theorem close {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w) {q B : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (R : Vec d → ℝ)
    (H : ∀ v, dot v v = 1 →
      R v ≤ q * B + (1 - q) * ∑ i, w i * dot (u i) v ^ 2 * R (u i))
    {v : Vec d} (hv : dot v v = 1) : R v ≤ B := by
  have key : ∀ M, (∀ i, R (u i) ≤ M) → ∀ v, dot v v = 1 → R v ≤ q * B + (1 - q) * M :=
    fun M hM v hv => (H v hv).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (avg_le hF hv hM) (by linarith)))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    have := frame_sum hF hv
    simp at this
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => R (u i)) hne
  have hM : ∀ i, R (u i) ≤ R (u j) := fun i => hj i (Finset.mem_univ i)
  have h1 := key _ hM (u j) (hF.unit j)
  have h2 : R (u j) ≤ B := by nlinarith
  have h3 := key B (fun i => (hM i).trans h2) v hv
  linarith

namespace Ctx

variable {p : ℝ} {u : Fin n → Vec d} {w : Fin n → ℝ} {ν : Fin n → Measure ℝ}

/-- Unnormalized variance in direction `v`. -/
noncomputable def cov (u : Fin n → Vec d) (ν : Fin n → Measure ℝ) (v : Vec d) : ℝ :=
  (wint (Measure.pi ν) (mass u) fun s => gcov u s v v).toReal

theorem cov_eq_sum (C : Ctx p u w ν) (v : Vec d) :
    wint (Measure.pi ν) (mass u) (fun s => gcov u s v v) =
      ∑ i, wint (Measure.pi ν) (mass u) (rowE u i v) := by
  rw [wint_congr _ _ (h := fun s => ∑ i, rowE u i v s)
    (C.ae_pos.mono fun s hs => gcov_energy C.hF hs v)]
  exact wint_sum _ _ _ _ (measurable_mass u) (fun i => measurable_rowE u i v)
    (C.ae_pos.mono fun s hs i _ => mul_nonneg (hs i).le (sq_nonneg _))

theorem phi_ne_top (C : Ctx p u w ν) (i : Fin n) (v : Vec d) :
    wint (Measure.pi ν) (mass u) (rowPhi p u i v) ≠ ∞ := by
  intro h
  apply C.wint_cov_ne_top v
  rw [C.cov_eq_sum]
  refine top_unique (le_trans ?_ (Finset.single_le_sum
    (f := fun i => wint (Measure.pi ν) (mass u) (rowE u i v)) (fun _ _ => zero_le)
    (Finset.mem_univ i)))
  rw [C.row_identity, h, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 (mul_pos (cst_pos C.hp) (C.hF.pos i))).ne'

theorem cov_eq_sum_phi (C : Ctx p u w ν) (v : Vec d) :
    cov u ν v = ∑ i, cst p * w i * (wint (Measure.pi ν) (mass u) (rowPhi p u i v)).toReal := by
  have hfin : ∀ i ∈ Finset.univ, wint (Measure.pi ν) (mass u) (rowE u i v) ≠ ∞ := fun i _ => by
    rw [C.row_identity]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (C.phi_ne_top i v)
  rw [cov, C.cov_eq_sum, ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.row_identity, ENNReal.toReal_ofReal_mul _ _ (mul_pos (cst_pos C.hp) (C.hF.pos i)).le]

theorem pointwise (C : Ctx p u w ν) {v : Vec d} (hv : dot v v = 1) {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) :
    2 * gcov u s v v ≤ p / 2 * target p +
      (∑ i, cst p * w i * rowPhi p u i v s +
        ∑ i, (1 - p / 2) * (w i * dot (u i) v ^ 2) * gcov u s (u i) (u i)) := by
  have h : ∑ i, w i * (2 * (dot (u i) v * gcov u s (u i) v)) ≤
      ∑ i, (p / 2 * target p * (w i * dot (u i) v ^ 2) + (cst p * w i * rowPhi p u i v s +
        (1 - p / 2) * (w i * dot (u i) v ^ 2) * gcov u s (u i) (u i))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left
      (row_bound (γ := gcov u s (u i) v) (a := dot (u i) v) C.hp C.hp2 (gcov_pos C.hF hs i))
      (C.hF.pos i).le
    refine this.trans_eq ?_
    unfold rowPhi; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, frame_sum C.hF hv,
    mul_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [gcov_expand (s := s) C.hF v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cov_step (C : Ctx p u w ν) {v : Vec d} (hv : dot v v = 1) :
    cov u ν v ≤ p / 2 * (target p * (∫⁻ s, mass u s ∂Measure.pi ν).toReal) +
      (1 - p / 2) * ∑ i, w i * dot (u i) v ^ 2 * cov u ν (u i) := by
  have hp := C.hp
  have hp2 := C.hp2
  have hW := target_pos hp
  have hc := cst_pos hp
  have hq : 0 ≤ 1 - p / 2 := by linarith
  let c : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => cst p * w i)
    (fun i => (1 - p / 2) * (w i * dot (u i) v ^ 2))
  let g : Fin n ⊕ Fin n → (Fin n → ℝ) → ℝ := Sum.elim (fun i => rowPhi p u i v)
    (fun i s => gcov u s (u i) (u i))
  have H := wint_le (Measure.pi ν) (mass u) Finset.univ (measurable_mass u) C.total_mass_ne_top
    (p / 2 * target p) (by positivity) c
    (by rintro (i | i) <;> have := C.hF.pos i <;> simp only [c, Sum.elim_inl, Sum.elim_inr] <;>
      positivity)
    g (by rintro (i | i); exacts [measurable_rowPhi p u i v, measurable_gcov u _ _])
    (by rintro (i | i) -; exacts [C.phi_ne_top i v, C.wint_cov_ne_top _])
    (fun s => 2 * gcov u s v v)
    (C.ae_pos.mono fun s hs => ⟨by
      rintro (i | i) -
      exacts [rowPhi_nonneg p u i v (gcov_pos C.hF hs i).le, (gcov_pos C.hF hs i).le], by
      rw [Fintype.sum_sum_type]; exact C.pointwise hv hs⟩)
  rw [wint_const_mul _ _ zero_le_two, ENNReal.toReal_ofReal_mul _ _ zero_le_two,
    Fintype.sum_sum_type] at H
  simp only [c, g, Sum.elim_inl, Sum.elim_inr] at H
  rw [← C.cov_eq_sum_phi v] at H
  have e : ∑ i, (1 - p / 2) * (w i * dot (u i) v ^ 2) *
      (wint (Measure.pi ν) (mass u) fun s => gcov u s (u i) (u i)).toReal =
      (1 - p / 2) * ∑ i, w i * dot (u i) v ^ 2 * cov u ν (u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold cov; ring
  rw [e] at H
  unfold cov at H ⊢
  linarith

theorem main (C : Ctx p u w ν) {v : Vec d} (hv : dot v v = 1) :
    p * gibbsExp (frameEnergy p u w) (fun x => |dot v x| ^ p) ≤ 3 / (p + 1) := by
  have hp := C.hp
  have hp2 := C.hp2
  have hW := target_pos hp
  have hc := cst_pos hp
  have hκ := gaussMoment_pos hp
  have hq : 0 ≤ 1 - p / 2 := by linarith
  have hT := frame_mass_pos p hp C.hF
  have hTe : (∫⁻ s, mass u s ∂Measure.pi ν).toReal = ∫ x, exp (-frameEnergy p u w x) := by
    rw [C.total_mass, ENNReal.toReal_ofReal hT.le]
  have hcov := close C.hF (q := p / 2) (by linarith) (by linarith) (cov u ν)
    (fun v hv => C.cov_step hv) hv
  let A := (1 - p / 2) * (cst p)⁻¹ * gaussMoment p
  let B := p / 2 * (cst p)⁻¹ / target p * gaussMoment p
  have H := wint_le (Measure.pi ν) (mass u) (Finset.univ : Finset Unit) (measurable_mass u)
    C.total_mass_ne_top A (by positivity) (fun _ => B) (fun _ => by positivity)
    (fun _ s => gcov u s v v) (fun _ => measurable_gcov u v v)
    (fun _ _ => C.wint_cov_ne_top v)
    (fun s => gcov u s v v ^ (p / 2) * gaussMoment p)
    (C.ae_pos.mono fun s hs => ⟨fun _ _ => gcov_self_nonneg C.hF hs v, by
      rw [Fintype.sum_unique]
      have := mul_le_mul_of_nonneg_right
        (tangent_bound hp hp2 (gcov_self_nonneg C.hF hs v)) hκ.le
      refine this.trans_eq ?_
      simp only [A, B]; ring⟩)
  rw [C.wint_mom v hp (by linarith), Fintype.sum_unique] at H
  have hN : 0 ≤ ∫ x, mom v p x * exp (-frameEnergy p u w x) :=
    integral_nonneg fun x => mul_nonneg (mom_nonneg v p x) (exp_pos _).le
  rw [ENNReal.toReal_ofReal hN] at H
  have hB : 0 ≤ B := by positivity
  have H2 := mul_le_mul_of_nonneg_left hcov hB
  have H3 : A * (∫⁻ s, mass u s ∂Measure.pi ν).toReal +
      B * (target p * (∫⁻ s, mass u s ∂Measure.pi ν).toReal) =
      (cst p)⁻¹ * gaussMoment p * (∫⁻ s, mass u s ∂Measure.pi ν).toReal := by
    simp only [A, B]; field_simp; ring
  have H4 : (∫ x, mom v p x * exp (-frameEnergy p u w x)) ≤
      (cst p)⁻¹ * gaussMoment p * ∫ x, exp (-frameEnergy p u w x) := by
    rw [← hTe, ← H3]
    unfold cov at H2
    linarith
  have H5 : p * ((cst p)⁻¹ * gaussMoment p) = 3 / (p + 1) := by
    unfold cst; field_simp
  rw [← H5]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  unfold gibbsExp
  rw [div_le_iff₀ hT]
  exact H4

end Ctx

end UpperAux

/-- Upper bound in Lewis coordinates. -/
theorem upper_bound (p : ℝ) (hp : 0 < p) (hp2 : p < 2) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) (v : Vec d) (hv : dot v v = 1) :
    p * gibbsExp (frameEnergy p u w) (fun x => |dot v x| ^ p) ≤ 3 / (p + 1) := by
  choose ν hν using fun i => exists_mixingLaw p (w i) hp hp2 (hF.pos i)
  exact UpperAux.Ctx.main ⟨hp, hp2, hF, hν⟩ hv

end GibbsLewis
