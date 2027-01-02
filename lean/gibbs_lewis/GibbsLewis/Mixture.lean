import GibbsLewis.Common

/-! # `exp (-w |t|^p)` as a mixture of Gaussians -/

namespace GibbsLewis.MixAux

section

open MeasureTheory ProbabilityTheory Real Filter Topology Finset
open scoped ENNReal Nat

/-- Laplace kernel `exp (-(z * x))` on `ℝ≥0∞`, for `z > 0`. -/
noncomputable def kern (z : ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ∞ then 0 else ENNReal.ofReal (exp (-(z * x.toReal)))

lemma kern_top (z : ℝ) : kern z ∞ = 0 := by simp [kern]

lemma kern_of_ne_top (z : ℝ) {x : ℝ≥0∞} (hx : x ≠ ∞) :
    kern z x = ENNReal.ofReal (exp (-(z * x.toReal))) := by simp [kern, hx]

lemma kern_ofReal (z : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    kern z (ENNReal.ofReal x) = ENNReal.ofReal (exp (-(z * x))) := by
  rw [kern_of_ne_top z ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

lemma kern_zero (z : ℝ) : kern z 0 = 1 := by simp [kern]

lemma measurable_kern (z : ℝ) : Measurable (kern z) := by
  unfold kern
  refine Measurable.ite (measurableSet_singleton ∞) measurable_const ?_
  fun_prop

lemma kern_le_one {z : ℝ} (hz : 0 ≤ z) (x : ℝ≥0∞) : kern z x ≤ 1 := by
  by_cases hx : x = ∞
  · simp [hx, kern_top]
  · rw [kern_of_ne_top z hx, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [exp_le_one_iff, neg_nonpos]
    positivity

lemma kern_add (z : ℝ) (x y : ℝ≥0∞) : kern z (x + y) = kern z x * kern z y := by
  by_cases hx : x = ∞
  · simp [hx, kern_top]
  by_cases hy : y = ∞
  · simp [hy, kern_top]
  rw [kern_of_ne_top z hx, kern_of_ne_top z hy, kern_of_ne_top z (ENNReal.add_ne_top.2 ⟨hx, hy⟩),
    ENNReal.toReal_add hx hy, ← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]
  congr 2; ring

lemma kern_sum (z : ℝ) (s : Finset ℕ) (x : ℕ → ℝ≥0∞) :
    kern z (∑ i ∈ s, x i) = ∏ i ∈ s, kern z (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [kern_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, kern_add, ih]

lemma kern_anti {z : ℝ} (hz : 0 ≤ z) : Antitone (kern z) := by
  intro x y hxy
  by_cases hy : y = ∞
  · simp [hy, kern_top]
  have hx : x ≠ ∞ := ne_top_of_le_ne_top hy hxy
  rw [kern_of_ne_top z hx, kern_of_ne_top z hy]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hy hxy) hz

lemma tendsto_kern_tsum {z : ℝ} (hz : 0 < z) (x : ℕ → ℝ≥0∞) :
    Tendsto (fun n => kern z (∑ i ∈ range n, x i)) atTop (𝓝 (kern z (∑' i, x i))) := by
  have ht := ENNReal.tendsto_nat_tsum x
  by_cases hx : ∑' i, x i = ∞
  · rw [hx, kern_top]
    rw [hx] at ht
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    -- choose M with exp (-(z*M)) ≤ ε
    have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (exp (-(z * M)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz))
      simpa using this
    obtain ⟨M, hM, hM0⟩ := ((hlim.eventually (ge_mem_nhds hε)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    filter_upwards [ht.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := M)))] with n hn
    refine (kern_anti hz.le hn.le).trans ?_
    rw [kern_ofReal z hM0]
    exact hM
  · rw [kern_of_ne_top z hx]
    have hfin : ∀ n, ∑ i ∈ range n, x i ≠ ∞ := fun n =>
      ne_top_of_le_ne_top hx (sum_le_tsum _)
    simp_rw [kern_of_ne_top z (hfin _)]
    have := (ENNReal.tendsto_toReal hx).comp ht
    exact ENNReal.tendsto_ofReal ((this.const_mul z).neg.rexp)

lemma measurable_psum (n : ℕ) : Measurable fun x : ℕ → ℝ≥0∞ => ∑ i ∈ range n, x i :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

lemma lintegral_kern_psum (μ : ℕ → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)]
    (z : ℝ) (n : ℕ) :
    ∫⁻ x, kern z (∑ i ∈ range n, x i) ∂Measure.infinitePi μ =
      ∏ i ∈ range n, ∫⁻ y, kern z y ∂μ i := by
  simp_rw [kern_sum]
  have hind : iIndepFun (fun i (x : ℕ → ℝ≥0∞) => kern z (x i)) (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ y => kern z y) fun _ => measurable_kern z
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range n) _ hind
    fun i => (measurable_kern z).comp (measurable_pi_apply i)]
  refine prod_congr rfl fun i _ => ?_
  rw [← lintegral_map (measurable_kern z) (measurable_pi_apply i), Measure.infinitePi_map_eval]

/-- Generating function of the rate-one Poisson law. -/
lemma lintegral_poisson_pow {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ k, ENNReal.ofReal m ^ k ∂poissonMeasure 1 = ENNReal.ofReal (exp (m - 1)) := by
  rw [lintegral_countable']
  have hs : HasSum (fun k : ℕ => m ^ k * (exp (-1) / k !)) (exp (m - 1)) := by
    have := (NormedSpace.expSeries_div_hasSum_exp m).mul_right (exp (-1))
    rw [← exp_eq_exp_ℝ, ← exp_add, ← sub_eq_add_neg] at this
    convert this using 1
    ext k; ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable]
  congr 1; ext k
  rw [poissonMeasure_singleton, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hm]
  simp

/-- Compound Poisson law with rate one and jump law `μ`. -/
noncomputable def compound (μ : Measure ℝ≥0∞) : Measure ℝ≥0∞ :=
  ((poissonMeasure 1).prod (Measure.infinitePi fun _ : ℕ => μ)).map
    fun q => ∑ i ∈ range q.1, q.2 i

lemma measurable_csum : Measurable fun q : ℕ × (ℕ → ℝ≥0∞) => ∑ i ∈ range q.1, q.2 i :=
  measurable_from_prod_countable_right fun n => measurable_psum n

instance (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] : IsProbabilityMeasure (compound μ) := by
  unfold compound; infer_instance

lemma lintegral_kern_compound (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (z : ℝ) {m : ℝ}
    (hm : 0 ≤ m) (h : ∫⁻ y, kern z y ∂μ = ENNReal.ofReal m) :
    ∫⁻ y, kern z y ∂compound μ = ENNReal.ofReal (exp (m - 1)) := by
  rw [compound, lintegral_map (measurable_kern z) measurable_csum,
    lintegral_prod (fun q : ℕ × (ℕ → ℝ≥0∞) => kern z (∑ i ∈ range q.1, q.2 i))
      ((measurable_kern z).comp measurable_csum).aemeasurable,
    ← lintegral_poisson_pow hm]
  refine lintegral_congr fun k => ?_
  dsimp only
  rw [lintegral_kern_psum, h, prod_const, card_range]

lemma lintegral_kern_tsum (μ : ℕ → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)]
    {z : ℝ} (hz : 0 < z) (d : ℕ → ℝ) {D : ℝ}
    (h : ∀ i, ∫⁻ y, kern z y ∂μ i = ENNReal.ofReal (exp (-d i)))
    (hD : Tendsto (fun n => ∑ i ∈ range n, d i) atTop (𝓝 D)) :
    ∫⁻ x, kern z (∑' i, x i) ∂Measure.infinitePi μ = ENNReal.ofReal (exp (-D)) := by
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := Measure.infinitePi μ)
    (F := fun n x => kern z (∑ i ∈ range n, x i)) (f := fun x => kern z (∑' i, x i))
    (fun _ => 1) (fun n => (measurable_kern z).comp (measurable_psum n))
    (fun n => ae_of_all _ fun x => kern_le_one hz.le _) (by simp)
    (ae_of_all _ fun x => tendsto_kern_tsum hz x)
  have h2 := ENNReal.tendsto_ofReal hD.neg.rexp
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [lintegral_kern_psum, ← sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ => exp_nonneg _]
  simp_rw [h]

end

section

open MeasureTheory Real Filter Topology Set

/-- Jump size at intensity coordinate `u`. -/
noncomputable def jump (a u : ℝ) : ℝ := u ^ (-a⁻¹)

/-- Integrand of the Lévy exponent. -/
noncomputable def lg (a z u : ℝ) : ℝ := 1 - exp (-(z * jump a u))

/-- Lévy exponent. -/
noncomputable def psi (a z : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), lg a z u

lemma measurable_jump (a : ℝ) : Measurable (jump a) := by
  unfold jump; fun_prop

lemma measurable_lg (a z : ℝ) : Measurable (lg a z) := by
  unfold lg jump; fun_prop

lemma lg_nonneg (a : ℝ) {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) : 0 ≤ lg a z u := by
  unfold lg jump
  rw [sub_nonneg, exp_le_one_iff, neg_nonpos]
  positivity

lemma lg_le_one (a z u : ℝ) : lg a z u ≤ 1 := by
  unfold lg; linarith [exp_pos (-(z * jump a u))]

lemma lg_le (a z u : ℝ) : lg a z u ≤ z * jump a u := by
  unfold lg; linarith [add_one_le_exp (-(z * jump a u))]

lemma integrableOn_lg {a z : ℝ} (ha : 0 < a) (ha1 : a < 1) (hz : 0 ≤ z) :
    IntegrableOn (lg a z) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  have hm := (measurable_lg a z).aestronglyMeasurable (μ := volume)
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (integrableOn_const (C := (1 : ℝ))) hm.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    rw [Real.norm_of_nonneg (lg_nonneg a hz hu.1.le)]
    exact lg_le_one a z u
  · have hlt : -a⁻¹ < -1 := by
      rw [neg_lt_neg_iff]; exact (one_lt_inv₀ ha).2 ha1
    have hi : IntegrableOn (fun u => z * jump a u) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hlt one_pos).const_mul z
    refine Integrable.mono' hi hm.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    rw [Real.norm_of_nonneg (lg_nonneg a hz (zero_le_one.trans (le_of_lt hu)))]
    exact lg_le a z u

lemma psi_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : 0 < psi a 1 := by
  unfold psi
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => lg_nonneg a zero_le_one (le_of_lt hu))
    (integrableOn_lg ha ha1 zero_le_one)]
  have : Function.support (lg a 1) ∩ Ioi 0 = Ioi 0 := by
    refine inter_eq_right.2 fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    refine ne_of_gt ?_
    unfold lg jump
    rw [sub_pos, exp_lt_one_iff, neg_lt_zero]
    positivity
  rw [this, Real.volume_Ioi]
  simp

lemma psi_scale {a z : ℝ} (ha : 0 < a) (hz : 0 < z) : psi a z = psi a 1 * z ^ a := by
  have hb : 0 < z ^ (-a) := rpow_pos_of_pos hz _
  have h := integral_comp_mul_left_Ioi (lg a 1) 0 hb
  rw [mul_zero, smul_eq_mul, rpow_neg hz.le, inv_inv, ← rpow_neg hz.le] at h
  unfold psi
  rw [mul_comm, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  unfold lg jump
  rw [mul_rpow hb.le hu'.le, ← rpow_mul hz.le, one_mul]
  congr 4
  rw [show -a * -a⁻¹ = 1 by field_simp, rpow_one]

/-- The pieces `(n, n+1]` exhaust the exponent. -/
lemma tendsto_pieces {a z : ℝ} (ha : 0 < a) (ha1 : a < 1) (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ∫ u in Ioc (i : ℝ) (i + 1), lg a z u) atTop
      (𝓝 (psi a z)) := by
  have hi := integrableOn_lg ha ha1 hz
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := lg a z)
    (a := fun k : ℕ => (k : ℝ)) (n := n) fun k _ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp)]
      exact hi.mono_set fun u hu => lt_of_le_of_lt (Nat.cast_nonneg k) hu.1
  simp only [Nat.cast_zero, Nat.cast_succ] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (by simp)]

end

section

open MeasureTheory Real Filter Topology Set

lemma hasDerivAt_kern (s y : ℝ) :
    HasDerivAt (fun y => exp (-(s * y))) (-(s * exp (-(s * y)))) y := by
  have := ((hasDerivAt_id y).const_mul s).neg.exp
  convert this using 1
  · rfl
  · simp; ring

lemma hasDerivAt_target (a c : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y => exp (-(c * y ^ a))) (-(c * a * z ^ (a - 1) * exp (-(c * z ^ a)))) z := by
  have := (((hasDerivAt_rpow_const (p := a) (Or.inl hz.ne')).const_mul c).neg).exp
  convert this using 1
  simp; ring

lemma bound_mean {s y z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) (hy : z / 2 < y) :
    s * exp (-(s * y)) ≤ 2 / z := by
  have h1 : exp (-(s * y)) ≤ exp (-(s * (z / 2))) := by
    rw [exp_le_exp, neg_le_neg_iff]; gcongr
  have h2 : s * (z / 2) * exp (-(s * (z / 2))) ≤ 1 :=
    (mul_exp_neg_le_exp_neg_one _).trans (exp_le_one_iff.2 (by norm_num))
  rw [le_div_iff₀ hz]
  calc s * exp (-(s * y)) * z ≤ s * exp (-(s * (z / 2))) * z := by gcongr
    _ = 2 * (s * (z / 2) * exp (-(s * (z / 2)))) := by ring
    _ ≤ 2 := by linarith

lemma integrable_kern (ν : Measure ℝ) [IsFiniteMeasure ν] (hpos : ∀ᵐ s ∂ν, 0 < s)
    {z : ℝ} (hz : 0 ≤ z) : Integrable (fun s => exp (-(s * z))) ν := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hpos] with s hs
  rw [Real.norm_of_nonneg (exp_nonneg _), exp_le_one_iff, neg_nonpos]
  positivity

/-- Differentiating the Laplace transform. -/
lemma integral_mean (ν : Measure ℝ) [IsFiniteMeasure ν] (hpos : ∀ᵐ s ∂ν, 0 < s) (a c : ℝ)
    (hL : ∀ z, 0 < z → ∫ s, exp (-(s * z)) ∂ν = exp (-(c * z ^ a))) {z : ℝ} (hz : 0 < z) :
    Integrable (fun s => s * exp (-(s * z))) ν ∧
      ∫ s, s * exp (-(s * z)) ∂ν = c * a * z ^ (a - 1) * exp (-(c * z ^ a)) := by
  obtain ⟨hint, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun y s => exp (-(s * y))) (F' := fun y s => -(s * exp (-(s * y))))
    (bound := fun _ => 2 / z) (s := Ioi (z / 2)) (x₀ := z)
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun _ => by fun_prop)
    (integrable_kern ν hpos hz.le) (by fun_prop)
    (by
      filter_upwards [hpos] with s hs y hy
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      exact bound_mean hs.le hz hy)
    (integrable_const _) (Eventually.of_forall fun s y _ => hasDerivAt_kern s y)
  have heq : (fun y => ∫ s, exp (-(s * y)) ∂ν) =ᶠ[𝓝 z] fun y => exp (-(c * y ^ a)) := by
    filter_upwards [Ioi_mem_nhds hz] with y hy using hL y hy
  have := (hder.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_target a c hz)
  rw [integral_neg, neg_inj] at this
  exact ⟨by simpa using hint.neg, this⟩

end

section

open MeasureTheory Real Filter Topology Set
open scoped ENNReal

/-- Jump law on the `i`-th unit interval of intensity. -/
noncomputable def piece (a : ℝ) (i : ℕ) : Measure ℝ≥0∞ :=
  (volume.restrict (Ioc (i : ℝ) (i + 1))).map fun u => ENNReal.ofReal (jump a u)

lemma measurable_pieceMap (a : ℝ) : Measurable fun u => ENNReal.ofReal (jump a u) :=
  (measurable_jump a).ennreal_ofReal

instance (a : ℝ) (i : ℕ) : IsProbabilityMeasure (piece a i) := by
  constructor
  rw [piece, Measure.map_apply (measurable_pieceMap a) MeasurableSet.univ]
  simp

lemma lintegral_kern_piece (a : ℝ) (i : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∫⁻ y, kern z y ∂compound (piece a i) =
      ENNReal.ofReal (exp (-∫ u in Ioc (i : ℝ) (i + 1), lg a z u)) := by
  have hnn : ∀ u ∈ Ioc (i : ℝ) (i + 1), 0 ≤ jump a u := fun u hu =>
    rpow_nonneg ((Nat.cast_nonneg i).trans hu.1.le) _
  have hint : IntegrableOn (fun u => exp (-(z * jump a u))) (Ioc (i : ℝ) (i + 1)) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((measurable_jump a).const_mul z).neg.exp.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
      rw [Real.norm_of_nonneg (exp_nonneg _), exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hz (hnn u hu)
  have hd : ∫ u in Ioc (i : ℝ) (i + 1), lg a z u =
      1 - ∫ u in Ioc (i : ℝ) (i + 1), exp (-(z * jump a u)) := by
    unfold lg
    rw [integral_sub (integrable_const _) hint]
    simp
  rw [hd, neg_sub]
  refine lintegral_kern_compound _ z (integral_nonneg fun _ => exp_nonneg _) ?_
  rw [piece, lintegral_map (measurable_kern z) (measurable_pieceMap a),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => exp_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Ioc fun u hu => kern_ofReal z (hnn u hu)

/-- Law of the total sum, on `ℝ≥0∞`. -/
noncomputable def raw (a : ℝ) : Measure ℝ≥0∞ :=
  (Measure.infinitePi fun i => compound (piece a i)).map fun x => ∑' i, x i

lemma measurable_tsum' : Measurable fun x : ℕ → ℝ≥0∞ => ∑' i, x i :=
  Measurable.tsum fun i => measurable_pi_apply i

instance (a : ℝ) : IsProbabilityMeasure (raw a) := by
  unfold raw; infer_instance

lemma lintegral_kern_raw {a z : ℝ} (ha : 0 < a) (ha1 : a < 1) (hz : 0 < z) :
    ∫⁻ x, kern z x ∂raw a = ENNReal.ofReal (exp (-(psi a 1 * z ^ a))) := by
  rw [raw, lintegral_map (measurable_kern z) measurable_tsum', ← psi_scale ha hz]
  exact lintegral_kern_tsum _ hz _ (fun i => lintegral_kern_piece a i hz.le)
    (tendsto_pieces ha ha1 hz.le)

/-- For any `v > 0` some `z > 0` has `K * z ^ a = v`. -/
lemma exists_scale {a K v : ℝ} (ha : 0 < a) (hK : 0 < K) (hv : 0 < v) :
    ∃ z > 0, K * z ^ a = v := by
  refine ⟨(v / K) ^ a⁻¹, by positivity, ?_⟩
  rw [rpow_inv_rpow (by positivity) ha.ne']
  field_simp

lemma eq_zero_of_forall_le_exp {q : ℝ≥0∞}
    (h : ∀ v : ℝ, 0 < v → q ≤ ENNReal.ofReal (exp (-v))) : q = 0 := by
  have := ENNReal.tendsto_ofReal tendsto_exp_neg_atTop_nhds_zero
  rw [ENNReal.ofReal_zero] at this
  exact le_antisymm (ge_of_tendsto this ((eventually_gt_atTop 0).mono h)) bot_le

lemma ae_raw_good (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] {a K : ℝ} (ha : 0 < a)
    (hK : 0 < K) (hL : ∀ z > 0, ∫⁻ x, kern z x ∂μ = ENNReal.ofReal (exp (-(K * z ^ a)))) :
    ∀ᵐ x ∂μ, 0 < x.toReal := by
  have hL' : ∀ v > 0, ∃ z > 0, ∫⁻ x, kern z x ∂μ = ENNReal.ofReal (exp (-v)) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := exists_scale ha hK hv
    exact ⟨z, hz, hL z hz⟩
  have h0 : μ {0} = 0 := by
    refine eq_zero_of_forall_le_exp fun v hv => ?_
    obtain ⟨z, hz, h⟩ := hL' v hv
    rw [← h]
    calc μ {0} = ∫⁻ x in {0}, kern z x ∂μ := by simp [kern_zero]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have htop : μ {∞} = 0 := by
    have hs : MeasurableSet ({∞} : Set ℝ≥0∞) := measurableSet_singleton _
    have key : ∀ v > 0, ENNReal.ofReal (exp (-v)) ≤ μ {∞}ᶜ := by
      intro v hv
      obtain ⟨z, hz, h⟩ := hL' v hv
      rw [← h, ← lintegral_add_compl (kern z) hs, lintegral_singleton, kern_top, zero_mul,
        zero_add]
      calc ∫⁻ x in {∞}ᶜ, kern z x ∂μ ≤ ∫⁻ _ in {∞}ᶜ, 1 ∂μ :=
            lintegral_mono fun x => kern_le_one hz.le x
        _ = _ := by simp
    have hc : Continuous fun v : ℝ => exp (-v) := by fun_prop
    have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (exp (-v))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (exp (-0)))) :=
      ENNReal.tendsto_ofReal (hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    have h1 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun v hv => key v hv)
    have h2 := measure_add_measure_compl (μ := μ) hs
    rw [measure_univ] at h2
    simp only [neg_zero, exp_zero, ENNReal.ofReal_one] at h1
    rw [← nonpos_iff_eq_zero, ← ENNReal.add_le_add_iff_right ENNReal.one_ne_top, zero_add]
    calc μ {∞} + 1 ≤ μ {∞} + μ {∞}ᶜ := by gcongr
      _ = 1 := h2
  have h0' : ∀ᵐ x ∂μ, x ≠ 0 := by simpa [ae_iff] using h0
  have htop' : ∀ᵐ x ∂μ, x ≠ ∞ := by simpa [ae_iff] using htop
  filter_upwards [h0', htop'] with x hx hx' using ENNReal.toReal_pos hx hx'

lemma exists_law {a c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hc : 0 < c) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ s ∂ν, 0 < s) ∧
      ∀ z > 0, ∫ s, exp (-(s * z)) ∂ν = exp (-(c * z ^ a)) := by
  have hK := psi_pos ha ha1
  obtain ⟨r, hr, hrc⟩ := exists_scale ha hK hc
  have hgood := ae_raw_good (raw a) ha hK fun z hz => lintegral_kern_raw ha ha1 hz
  have hm : Measurable fun x : ℝ≥0∞ => r * x.toReal := by fun_prop
  refine ⟨(raw a).map fun x => r * x.toReal, inferInstance, ?_, fun z hz => ?_⟩
  · rw [ae_map_iff (p := fun s => 0 < s) hm.aemeasurable (measurableSet_lt measurable_const measurable_id)]
    filter_upwards [hgood] with x hx using mul_pos hr hx
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    have h := lintegral_kern_raw ha ha1 (mul_pos hr hz)
    rw [mul_rpow hr.le hz.le, ← mul_assoc, hrc] at h
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => exp_nonneg _)
      (by fun_prop)]
    have : ∫⁻ x, ENNReal.ofReal (exp (-(r * x.toReal * z))) ∂raw a =
        ∫⁻ x, kern (r * z) x ∂raw a := by
      refine lintegral_congr_ae ?_
      filter_upwards [hgood] with x hx
      rw [kern_of_ne_top _ (ENNReal.toReal_pos_iff.1 hx).2.ne]
      congr 3; ring
    rw [this, h, ENNReal.toReal_ofReal (exp_nonneg _)]

lemma abs_rpow_eq {p : ℝ} (w t : ℝ) :
    w * |t| ^ p = w * 2 ^ (p / 2) * (t ^ 2 / 2) ^ (p / 2) := by
  rw [mul_assoc, ← mul_rpow zero_le_two (by positivity), mul_div_cancel₀ _ two_ne_zero,
    ← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg t)]
  congr 2; push_cast; ring

end

end GibbsLewis.MixAux

namespace GibbsLewis

open MeasureTheory Real
open scoped ENNReal

/-- `ν` is a mixing law for `exp (-w |t|^p)`. -/
structure IsMixingLaw (p w : ℝ) (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  pos : ∀ᵐ s ∂ν, 0 < s
  laplace : ∀ t : ℝ, ∫⁻ s, ENNReal.ofReal (exp (-(s * t ^ 2 / 2))) ∂ν =
    ENNReal.ofReal (exp (-(w * |t| ^ p)))
  /-- `E[s | t] t² = p w |t|^p`. -/
  mean : ∀ t : ℝ, ∫⁻ s, ENNReal.ofReal (s * t ^ 2 * exp (-(s * t ^ 2 / 2))) ∂ν =
    ENNReal.ofReal (p * w * |t| ^ p * exp (-(w * |t| ^ p)))

theorem exists_mixingLaw (p w : ℝ) (hp : 0 < p) (hp2 : p < 2) (hw : 0 < w) :
    ∃ ν : Measure ℝ, IsMixingLaw p w ν := by
  have ha : 0 < p / 2 := by positivity
  have ha1 : p / 2 < 1 := by linarith
  obtain ⟨ν, hprob, hpos, hL⟩ := MixAux.exists_law (c := w * 2 ^ (p / 2)) ha ha1 (by positivity)
  refine ⟨ν, hprob, hpos, fun t => ?_, fun t => ?_⟩
  · have e : ∀ s : ℝ, s * t ^ 2 / 2 = s * (t ^ 2 / 2) := fun s => by ring
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (MixAux.integrable_kern ν hpos (by positivity))
      (ae_of_all _ fun _ => exp_nonneg _)]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [zero_rpow hp.ne']
    · rw [hL _ (by positivity), MixAux.abs_rpow_eq]
  · rcases eq_or_ne t 0 with rfl | ht
    · simp [zero_rpow hp.ne']
    have hz : 0 < t ^ 2 / 2 := by positivity
    obtain ⟨hint, hmean⟩ := MixAux.integral_mean ν hpos _ _ hL hz
    have e : ∀ s : ℝ, s * t ^ 2 * exp (-(s * t ^ 2 / 2)) =
        t ^ 2 * (s * exp (-(s * (t ^ 2 / 2)))) := fun s => by
      rw [mul_div_assoc]; ring
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _), integral_const_mul, hmean,
      mul_assoc p w, MixAux.abs_rpow_eq, rpow_sub_one hz.ne']
    · congr 1
      field_simp
    · filter_upwards [hpos] with s hs
      positivity

end GibbsLewis
