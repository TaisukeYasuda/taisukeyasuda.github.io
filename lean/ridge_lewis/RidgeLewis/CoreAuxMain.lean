import RidgeLewis.CoreAuxAvg

namespace RidgeLewis.CoreAux

open Real Finset Module MeasureTheory
open scoped RealInnerProductSpace

variable {n d : ℕ}

theorem two_rpow_half_le : (2 * 1 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
  rw [mul_one]
  calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := rpow_one 2

/-- Markov's inequality, ignoring null outcomes. -/
theorem markov {pr : Fin n → ℝ} (hpr : IsProb pr) {Z : (Fin n → Bool) → ℝ}
    (hZ : ∀ s, 0 ≤ Z s) {τ : ℝ} (hτ : 0 < τ) (hE : bexp pr Z ≤ τ / 10)
    {E : (Fin n → Bool) → Prop} (h : ∀ s, bernProb pr s ≠ 0 → Z s ≤ τ → E s) :
    9 / 10 ≤ prob pr E := by
  let Z' : (Fin n → Bool) → ℝ := fun s => if bernProb pr s = 0 then 2 * τ else Z s
  have hZ' : ∀ s, 0 ≤ Z' s := fun s => by
    simp only [Z']
    split_ifs
    · linarith
    · exact hZ s
  have himp : ∀ s, Z' s ≤ τ → E s := fun s hs => by
    simp only [Z'] at hs
    split_ifs at hs with h0
    · linarith
    · exact h s h0 hs
  have h1 := prob_ge_of_bexp hpr hZ' hτ himp
  have h2 : bexp pr Z' = bexp pr Z := by
    refine sum_congr rfl fun s _ => ?_
    simp only [Z']
    split_ifs with h0
    · rw [h0, zero_mul, zero_mul]
    · rfl
  rw [h2] at h1
  have h3 : bexp pr Z / τ ≤ 1 / 10 := by rw [div_le_iff₀ hτ]; linarith
  linarith

/-- The true sampling error. -/
noncomputable def terr (pr : Fin n → ℝ) (a : Fin n → Vec d) (s : Fin n → Bool)
    (F : Subspace d) : ℝ :=
  (∑ i, bernWeight pr s i * ‖resid F (a i)‖ ^ (1 : ℝ)) - cost 1 a F

theorem err_norm_eq {pr : Fin n → ℝ} (hpr : IsProb pr) (a : Fin n → Vec d)
    {s : Fin n → Bool} (hs : bernProb pr s ≠ 0) (F : Subspace d) :
    err pr s (fun i => ‖resid F (a i)‖) = terr pr a s F := by
  rw [err_eq hpr hs, terr, cost_one, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [abs_norm, rpow_one]; ring

theorem exists_witness (pr : Fin n → ℝ) (a : Fin n → Vec d) (k : ℕ) (ε : ℝ)
    (s : Fin n → Bool) :
    ∃ F : Subspace d, finrank ℝ F ≤ k ∧
      (|terr pr a s F| ≤ ε * cost 1 a F →
        ∀ F' : Subspace d, finrank ℝ F' ≤ k → |terr pr a s F'| ≤ ε * cost 1 a F') := by
  by_cases h : ∀ F' : Subspace d, finrank ℝ F' ≤ k → |terr pr a s F'| ≤ ε * cost 1 a F'
  · exact ⟨⊥, by simp, fun _ => h⟩
  · obtain ⟨F, hF⟩ := not_forall.1 h
    obtain ⟨hF, hlt⟩ := Classical.not_imp.1 hF
    exact ⟨F, hF, fun hle => absurd hle hlt⟩

namespace Ctx

variable (C : Ctx n d)

theorem exists_head : ∃ H : Subspace d, dim H ≤ 4 * C.k ∧
    ∀ i, ‖resid H (C.a i)‖ ≤ 2 * C.lam * C.w i := by
  obtain ⟨h1, h2, -⟩ := bicriteria C.hs le_rfl (C.hw.oneSided C.hs)
  refine ⟨_, by linarith [C.hmass], fun i => ?_⟩
  have := h2 i
  rw [rpow_one] at this
  have hlam := C.hs.lam_pos
  have hw := C.hw.pos i
  refine this.trans ?_
  gcongr
  exact two_rpow_half_le

noncomputable def R0 (A : Averaging d) : ℝ := A.c ^ 2 * (C.lam * C.k) ^ 2

theorem R0_pos (A : Averaging d) : 0 < C.R0 A := by
  have := A.c_pos; have := C.hs.lam_pos; have := C.k_pos
  unfold R0; positivity

theorem cont_bud (A : Averaging d) (H F : Subspace d) :
    Continuous fun g => C.bud (C.R0 A) (xop H F g) := by
  unfold bud phi
  have h1 : Continuous fun g => ∑ i, |⟪C.a i, xop H F g⟫| :=
    continuous_finsetSum _ fun i _ => (continuous_const.inner (cont_xop H F)).abs
  exact ((h1.pow 2).add (continuous_const.mul ((cont_xop H F).norm.pow 2))).add
    continuous_const

theorem maj_bud (A : Averaging d) {H F : Subspace d} (hH : dim H ≤ 4 * C.k)
    (hb : ∀ i, ‖resid H (C.a i)‖ ≤ 2 * C.lam * C.w i) (hF : dim F ≤ C.k)
    (hcst : C.lam * C.k ≤ 2 * cost 1 C.a F) :
    Maj A (fun g => C.bud (C.R0 A) (xop H F g)) (1000 * (A.c * cost 1 C.a F) ^ 2) := by
  have hc := A.c_pos
  have hlam := C.hs.lam_pos
  have hk := C.k_pos
  have h1 : Maj A (fun g => phi C.a (xop H F g) ^ 2)
      (4 * A.c ^ 2 * (∑ i, ‖xop H F (C.a i)‖) ^ 2) :=
    (maj_phi A fun i => xop H F (C.a i)).congr fun g => by
      simp only [phi, inner_xop]
  have h2 := (maj_xop A H F).mul (c := C.lam ^ 2 * C.k) (by positivity)
  refine ((h1.add h2).add (Maj.const A (C.R0 A))).mono ?_
  set cst := cost 1 C.a F with hcdef
  have hU0 : 0 ≤ ∑ i, ‖xop H F (C.a i)‖ := sum_nonneg fun _ _ => norm_nonneg _
  have hU : ∑ i, ‖xop H F (C.a i)‖ ≤ 9 * cst := by
    have : ∑ i, ‖xop H F (C.a i)‖ ≤ ∑ i, (‖resid F (C.a i)‖ + 2 * C.lam * C.w i) :=
      sum_le_sum fun i _ => (norm_xop_le H F _).trans (by linarith [hb i])
    rw [sum_add_distrib, ← mul_sum, ← cost_one] at this
    have hm : 2 * C.lam * mass C.w ≤ 2 * C.lam * (2 * C.k) := by gcongr; exact C.hmass
    unfold mass at hm
    rw [← hcdef] at this
    linarith
  have hU2 : (∑ i, ‖xop H F (C.a i)‖) ^ 2 ≤ (9 * cst) ^ 2 := pow_le_pow_left₀ hU0 hU 2
  have hL2 : (C.lam * C.k) ^ 2 ≤ (2 * cst) ^ 2 := pow_le_pow_left₀ (by positivity) hcst 2
  have hD : dim H + dim F ≤ 5 * C.k := by linarith
  have hc2 : 0 ≤ A.c ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hU2 hc2
  have e2 := mul_le_mul_of_nonneg_left hL2 hc2
  have e3 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ C.lam ^ 2 * C.k * A.c ^ 2)
  have e4 : 0 ≤ A.c ^ 2 * cst ^ 2 := by positivity
  unfold R0
  linarith

theorem maj_tv (A : Averaging d) {H : Subspace d}
    (hb : ∀ i, ‖resid H (C.a i)‖ ≤ 2 * C.lam * C.w i) :
    Maj A (fun g => C.tv fun i => ⟪resid H (C.a i), g⟫) (32 * A.c ^ 2 * C.lam ^ 2 * C.k) := by
  have hlam := C.hs.lam_pos
  have h := Maj.sum (A := A) fun i =>
    (Maj.sq A (resid H (C.a i))).mul (inv_nonneg.2 (C.hw.pos i).le)
  refine (h.congr fun g => ?_).mono ?_
  · exact sum_congr rfl fun i _ => by rw [div_eq_inv_mul]
  · calc ∑ i, (C.w i)⁻¹ * (4 * A.c ^ 2 * ‖resid H (C.a i)‖ ^ 2)
        ≤ ∑ i, 16 * A.c ^ 2 * C.lam ^ 2 * C.w i := by
          refine sum_le_sum fun i _ => ?_
          have hw := C.hw.pos i
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
          calc _ ≤ (C.w i)⁻¹ * (4 * A.c ^ 2 * (2 * C.lam * C.w i) ^ 2) := by gcongr
            _ = _ := by field_simp; ring
      _ = 16 * A.c ^ 2 * C.lam ^ 2 * mass C.w := by rw [mass, mul_sum]
      _ ≤ 16 * A.c ^ 2 * C.lam ^ 2 * (2 * C.k) := by gcongr; exact C.hmass
      _ = _ := by ring

/-- The normalized squared error of the witness of `s`. -/
noncomputable def ratio (A : Averaging d) (H F : Subspace d) (s : Fin n → Bool) (g : Vec d) :
    ℝ :=
  err C.pr s (fun i => ⟪resid F (C.a i), g⟫) ^ 2 / C.bud (C.R0 A) (xop H F g)

theorem int_ratio' (A : Averaging d) (H F : Subspace d) (s : Fin n → Bool) :
    Integrable (C.ratio A H F s) A.μ :=
  int_ratio A C.pr s (fun i => resid F (C.a i)) (C.R0_pos A) (fun _ => C.le_bud _ _)
    (C.cont_bud A H F)

theorem avg_bound (A : Averaging d) {H : Subspace d}
    (hb : ∀ i, ‖resid H (C.a i)‖ ≤ 2 * C.lam * C.w i) (F : (Fin n → Bool) → Subspace d) :
    bexp C.pr (fun s => ∫ g, C.ratio A H (F s) s g ∂A.μ) ≤
      60000 * (C.α⁻¹ * log (2 * n)) := by
  have hc := A.c_pos
  have hlam := C.hs.lam_pos
  have hk := C.k_pos
  have hα := C.hα
  have hR0 := C.R0_pos A
  have hL := half_le_log_n C.hn
  have hswap : bexp C.pr (fun s => ∫ g, C.ratio A H (F s) s g ∂A.μ) =
      ∫ g, bexp C.pr (fun s => C.ratio A H (F s) s g) ∂A.μ := by
    unfold bexp
    rw [integral_finsetSum _ fun s _ => (C.int_ratio' A H (F s) s).const_mul (bernProb C.pr s)]
    simp only [integral_const_mul]
  rw [hswap]
  have hmaj := (Maj.const A (40000 * (C.α⁻¹ * log (2 * n)))).add
    ((C.maj_tv A hb).mul (c := 200 * (C.α⁻¹ * (C.R0 A)⁻¹)) (by positivity))
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => ?_) hmaj.int
    (ae_of_all _ fun g => ?_)).trans (hmaj.le.trans ?_)
  · exact sum_nonneg fun s _ => mul_nonneg (bernProb_nonneg C.hpr s)
      (div_nonneg (sq_nonneg _) (C.bud_pos hR0 _).le)
  · exact C.dir_bound hR0 (fun i => ⟪resid H (C.a i), g⟫) (fun t => xop H (F t) g)
      (fun t i => ⟪resid (F t) (C.a i), g⟫) (fun t i => split_inner H (F t) _ g)
  · have e : 200 * (C.α⁻¹ * (C.R0 A)⁻¹) * (32 * A.c ^ 2 * C.lam ^ 2 * C.k) =
        6400 * C.α⁻¹ / C.k := by
      unfold R0; field_simp; ring
    rw [e]
    have h1 : 6400 * C.α⁻¹ / C.k ≤ 6400 * C.α⁻¹ := div_le_self (by positivity) C.hk
    have h2 : C.α⁻¹ ≤ 2 * (C.α⁻¹ * log (2 * n)) := by
      have := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 hα.le)
      linarith
    have h3 : 0 ≤ C.α⁻¹ := inv_nonneg.2 hα.le
    linarith

theorem main (A : Averaging d) {k : ℕ} (hkC : C.k = k) {ε : ℝ} (hε : 0 < ε)
    (hopt : 0 < opt 1 C.a k) (hscale : C.lam * C.k ≤ 2 * opt 1 C.a k)
    (hα : 10 ^ 10 * log (2 * n) / ε ^ 2 ≤ C.α) :
    9 / 10 ≤ prob C.pr fun s => IsCoreset 1 C.a k ε (bernWeight C.pr s) := by
  obtain ⟨H, hH, hb⟩ := C.exists_head
  choose F hF hwit using exists_witness C.pr C.a k ε
  refine markov C.hpr (Z := fun s => ∫ g, C.ratio A H (F s) s g ∂A.μ)
    (fun s => integral_nonneg fun g => div_nonneg (sq_nonneg _) (C.bud_pos (C.R0_pos A) _).le)
    (τ := ε ^ 2 / (4 * 1000)) (by positivity) ?_ ?_
  · refine (C.avg_bound A hb F).trans ?_
    have hα0 := C.hα
    rw [div_le_iff₀ (by positivity)] at hα
    rw [show 60000 * (C.α⁻¹ * log (2 * n)) = 60000 * log (2 * n) / C.α by ring,
      div_le_iff₀ hα0]
    have : 0 ≤ C.α * ε ^ 2 := by positivity
    linarith
  · intro s hs hle
    refine ⟨bernWeight_nonneg C.hpr s, hwit s ?_⟩
    rw [← err_norm_eq C.hpr C.a hs]
    have h1 := opt_le 1 C.a (hF s)
    have hdim : dim (F s) ≤ C.k := by rw [hkC]; unfold dim; exact_mod_cast hF s
    exact reduce_one (lt_of_lt_of_le hopt h1) hε (by norm_num) (int_err A C.pr s _)
      (integral_err A C.pr s _) (fun g => C.bud_pos (C.R0_pos A) _)
      (C.maj_bud A hH hb hdim (by linarith)) (C.int_ratio' A H (F s) s) hle

end Ctx

theorem oversample {k : ℕ} {lam ε α : ℝ} {a : Fin n → Vec d} {w pr : Fin n → ℝ}
    (hs : Setting 1 lam a) (hw : IsRLW 1 lam a w) (hk : 1 ≤ k) (hopt : 0 < opt 1 a k)
    (h1 : opt 1 a k ≤ lam * k) (h2 : lam * k ≤ 2 * opt 1 a k) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hα : 10 ^ 10 * log (2 * n) / ε ^ 2 ≤ α)
    (hpr : ∀ i, min 1 (α * w i) ≤ pr i ∧ pr i ≤ 1) :
    9 / 10 ≤ prob pr fun s => IsCoreset 1 a k ε (bernWeight pr s) := by
  have hn := n_pos hopt
  have hL := half_le_log_n hn
  have hε' : ε ^ 2 ≤ 1 := by nlinarith
  have hLα : log (2 * n) ≤ α := by
    refine le_trans ?_ hα
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hα0 : 0 < α := by linarith
  have hrate : ∀ i, pr i < 1 → α * w i ≤ pr i := fun i hi => by
    rcases min_le_iff.1 (hpr i).1 with h | h
    · linarith
    · exact h
  have hP : IsProb pr := fun i => ⟨lt_of_lt_of_le (lt_min one_pos (mul_pos hα0 (hw.pos i)))
    (hpr i).1, (hpr i).2⟩
  obtain ⟨A⟩ := nonempty_averaging d
  let C : Ctx n d := ⟨lam, k, α, a, w, pr, hs, hw, hP, by exact_mod_cast hk, hα0, hrate,
    mass_one hs hw h1, hn, hLα⟩
  exact C.main A rfl hε hopt h2 hα

theorem size_le (α : ℝ) (w : Fin n → ℝ) :
    expectedSize (fun i => min 1 (α * w i)) ≤ α * mass w := by
  rw [expectedSize_eq, mass, mul_sum]
  exact sum_le_sum fun i _ => min_le_right _ _

end RidgeLewis.CoreAux
