import GibbsLewis.Defs

/-! # Shared analytic lemmas -/

namespace GibbsLewis

open MeasureTheory Real Finset

variable {n d : ℕ}

/-- The `p`-th absolute moment of a standard Gaussian. -/
noncomputable def gaussMoment (r : ℝ) : ℝ := 2 ^ (r / 2) * Gamma ((r + 1) / 2) / √π

namespace CommonAux

/-! ### Inner product -/

theorem dot_comm (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add_right (x y z : Vec d) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_right (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_right (x : Vec d) (c : ℝ) (y : Vec d) : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dot_add_left (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_smul_left (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y := by
  rw [dot_comm, dot_smul_right, dot_comm y x]

theorem dot_sum_right {ι : Type*} (s : Finset ι) (x : Vec d) (y : ι → Vec d) :
    dot x (∑ i ∈ s, y i) = ∑ i ∈ s, dot x (y i) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem dot_zero_right (x : Vec d) : dot x 0 = 0 := by simp [dot]

theorem dot_self_nonneg (x : Vec d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)

theorem sq_apply_le_dot_self (x : Vec d) (k : Fin d) : x k ^ 2 ≤ dot x x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ k)

/-- Cauchy–Schwarz, squared form. -/
theorem dot_sq_le (x y : Vec d) : dot x y ^ 2 ≤ dot x x * dot y y := by
  simpa only [dot, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- Cauchy–Schwarz. -/
theorem abs_dot_le (x y : Vec d) : |dot x y| ≤ √(dot x x) * √(dot y y) := by
  rw [← Real.sqrt_mul (dot_self_nonneg x)]
  exact Real.abs_le_sqrt (dot_sq_le x y)

theorem continuous_dot (v : Vec d) : Continuous fun x : Vec d => dot v x := by
  unfold dot
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

theorem continuous_dot_self : Continuous fun x : Vec d => dot x x := by
  unfold dot
  exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul (continuous_apply k)

theorem measurable_dot (v : Vec d) : Measurable fun x : Vec d => dot v x :=
  (continuous_dot v).measurable

/-! ### Frames -/

theorem abs_rpow_eq_sq_rpow (a p : ℝ) : |a| ^ p = (a ^ 2) ^ (p / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg a)]
  congr 1
  push_cast
  ring

/-- Parseval identity for a frame. -/
theorem frame_sum_sq {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w) (x : Vec d) :
    ∑ i, w i * dot (u i) x ^ 2 = dot x x := by
  rw [← hF.iso x x]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem frame_dot_sq_le {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w) (i : Fin n)
    (x : Vec d) : dot (u i) x ^ 2 ≤ dot x x := by
  simpa [hF.unit i] using dot_sq_le (u i) x

theorem frameEnergy_nonneg (p : ℝ) {u : Fin n → Vec d} {w : Fin n → ℝ} (hF : IsFrame u w)
    (x : Vec d) : 0 ≤ frameEnergy p u w x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hF.pos i).le (rpow_nonneg (abs_nonneg _) _)

theorem continuous_frameEnergy {p : ℝ} (hp : 0 ≤ p) (u : Fin n → Vec d) (w : Fin n → ℝ) :
    Continuous (frameEnergy p u w) := by
  unfold frameEnergy
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_dot (u i)).abs.rpow_const fun _ => Or.inr hp)

theorem measurable_frameEnergy (p : ℝ) (u : Fin n → Vec d) (w : Fin n → ℝ) :
    Measurable (frameEnergy p u w) := by
  unfold frameEnergy
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((measurable_dot (u i)).abs.pow_const p)

/-- For every `p > 0`, the frame energy dominates a positive multiple of `‖x‖^p`. -/
theorem exists_frameEnergy_ge {p : ℝ} (hp : 0 < p) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) : ∃ c : ℝ, 0 < c ∧ ∀ x, c * dot x x ^ (p / 2) ≤ frameEnergy p u w x := by
  have hq : 0 < p / 2 := by linarith
  set q := p / 2 with hqdef
  have hw0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => (hF.pos i).le
  set W : ℝ := 1 + ∑ i, w i with hWdef
  have hW : 0 < W := by rw [hWdef]; linarith
  have hWq : 0 < W ^ q := rpow_pos_of_pos hW q
  have hterm0 : ∀ i, 0 ≤ W ^ q / w i := fun i => div_nonneg hWq.le (hF.pos i).le
  have hsum0 : 0 ≤ ∑ i, W ^ q / w i := Finset.sum_nonneg fun i _ => hterm0 i
  set A : ℝ := 1 + ∑ i, W ^ q / w i with hAdef
  have hA : 0 < A := by rw [hAdef]; linarith
  refine ⟨A⁻¹, inv_pos.2 hA, fun x => ?_⟩
  rw [inv_mul_le_iff₀ hA]
  have hF0 := frameEnergy_nonneg p hF x
  rcases (dot_self_nonneg x).eq_or_lt with h0 | hS
  · rw [← h0, zero_rpow hq.ne']
    exact mul_nonneg hA.le hF0
  · set S := dot x x with hSdef
    have hex : ∃ i, S ≤ W * dot (u i) x ^ 2 := by
      by_contra hne
      have hlt : ∀ i, W * dot (u i) x ^ 2 < S := fun i => not_le.1 fun h => hne ⟨i, h⟩
      have h1 : W * S ≤ (∑ i, w i) * S := by
        calc W * S = ∑ i, w i * (W * dot (u i) x ^ 2) := by
              rw [hSdef, ← frame_sum_sq hF x, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ i, w i * S :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hF.pos i).le
          _ = (∑ i, w i) * S := by rw [Finset.sum_mul]
      have h2 : W * S = S + (∑ i, w i) * S := by rw [hWdef]; ring
      linarith
    obtain ⟨i, hi⟩ := hex
    have hwi := hF.pos i
    have hai : 0 ≤ dot (u i) x ^ 2 := sq_nonneg _
    have haiq : 0 ≤ (dot (u i) x ^ 2) ^ q := rpow_nonneg hai q
    have hterm : w i * (dot (u i) x ^ 2) ^ q ≤ frameEnergy p u w x := by
      rw [hqdef, ← abs_rpow_eq_sq_rpow]
      exact Finset.single_le_sum (f := fun j => w j * |dot (u j) x| ^ p)
        (fun j _ => mul_nonneg (hF.pos j).le (rpow_nonneg (abs_nonneg _) _)) (Finset.mem_univ i)
    have hAi : W ^ q / w i ≤ A := by
      have := Finset.single_le_sum (f := fun j => W ^ q / w j) (fun j _ => hterm0 j)
        (Finset.mem_univ i)
      rw [hAdef]
      linarith
    calc S ^ q ≤ (W * dot (u i) x ^ 2) ^ q := rpow_le_rpow hS.le hi hq.le
      _ = W ^ q / w i * (w i * (dot (u i) x ^ 2) ^ q) := by
          rw [mul_rpow hW.le hai]
          field_simp
      _ ≤ A * frameEnergy p u w x := mul_le_mul hAi hterm (mul_nonneg hwi.le haiq) hA.le

/-! ### Integrability -/

/-- `log t` is eventually dominated by any positive multiple of `t ^ q`. -/
theorem exists_log_le_rpow {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ t : ℝ, 0 < t → log t ≤ K + ε * t ^ q := by
  refine ⟨-log (ε * q) / q, fun t ht => ?_⟩
  have hb : 0 < ε * q := mul_pos hε hq
  have htq : 0 < t ^ q := rpow_pos_of_pos ht q
  have h1 : log (ε * q * t ^ q) ≤ ε * q * t ^ q := log_le_self (mul_pos hb htq).le
  rw [log_mul hb.ne' htq.ne', log_rpow ht] at h1
  rw [← sub_le_iff_le_add, le_div_iff₀ hq]
  linarith

theorem one_add_rpow_le {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) :
    (1 + s) ^ q ≤ 2 ^ q * (1 + s ^ q) := by
  have h2 : 0 ≤ (2 : ℝ) ^ q := rpow_nonneg zero_le_two q
  have hsq : 0 ≤ s ^ q := rpow_nonneg hs q
  rcases le_total s 1 with h | h
  · calc (1 + s) ^ q ≤ (2 : ℝ) ^ q := rpow_le_rpow (by linarith) (by linarith) hq
      _ ≤ 2 ^ q * (1 + s ^ q) := le_mul_of_one_le_right h2 (by linarith)
  · calc (1 + s) ^ q ≤ (2 * s) ^ q := rpow_le_rpow (by linarith) (by linarith) hq
      _ = 2 ^ q * s ^ q := mul_rpow zero_le_two hs
      _ ≤ 2 ^ q * (1 + s ^ q) := mul_le_mul_of_nonneg_left (by linarith) h2

/-- Any polynomial in `s` is dominated by `exp F` when `F ≥ c s^q`. -/
theorem exists_pow_le_exp {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s F : ℝ, 0 ≤ s → c * s ^ q ≤ F → (1 + s) ^ m ≤ K * exp F := by
  have h2 : 0 < (2 : ℝ) ^ q := rpow_pos_of_pos two_pos q
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hε : 0 < c / ((m + 1) * 2 ^ q) := by positivity
  obtain ⟨K, hK⟩ := exists_log_le_rpow hq hε
  refine ⟨exp ((m + 1) * K + c), exp_pos _, fun s F hs hF => ?_⟩
  have ht : 0 < 1 + s := by linarith
  have hlog : 0 ≤ log (1 + s) := log_nonneg (by linarith)
  have h4 : ((m : ℝ) + 1) * log (1 + s) ≤ (m + 1) * K + c * (1 + s ^ q) := by
    calc ((m : ℝ) + 1) * log (1 + s)
        ≤ (m + 1) * (K + c / ((m + 1) * 2 ^ q) * (1 + s) ^ q) :=
          mul_le_mul_of_nonneg_left (hK _ ht) hm.le
      _ ≤ (m + 1) * (K + c / ((m + 1) * 2 ^ q) * (2 ^ q * (1 + s ^ q))) := by
          gcongr
          exact one_add_rpow_le hs hq.le
      _ = (m + 1) * K + c * (1 + s ^ q) := by
          field_simp
  rw [← exp_add, ← log_le_iff_le_exp (pow_pos ht m), log_pow]
  linarith

/-- Polynomial growth is integrable against `exp (-F)` whenever `F x ≥ c ‖x‖^(2q)`. -/
theorem integrable_mul_exp_neg_of_ge (F : Vec d → ℝ) (hFm : Measurable F) {c q : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hFq : ∀ x, c * dot x x ^ q ≤ F x)
    (f : Vec d → ℝ) (hf : Measurable f) (C : ℝ) (k : ℕ)
    (hb : ∀ x, |f x| ≤ C * (1 + dot x x) ^ k) :
    Integrable fun x => f x * exp (-F x) := by
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hb 0)
    have hpos : 0 < (1 + dot (0 : Vec d) 0) ^ k :=
      pow_pos (by linarith [dot_self_nonneg (0 : Vec d)]) k
    by_contra hneg
    exact absurd h (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hneg) hpos))
  obtain ⟨K, hK, hKb⟩ := exists_pow_le_exp hc hq (k + d)
  have hprod : Integrable fun x : Vec d => ∏ j, (1 + x j ^ 2)⁻¹ :=
    Integrable.fintype_prod (f := fun _ (t : ℝ) => (1 + t ^ 2)⁻¹) (μ := fun _ => volume)
      fun _ => integrable_inv_one_add_sq
  refine (hprod.const_mul (C * K)).mono' (hf.mul hFm.neg.exp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hs := dot_self_nonneg x
  have ht : 0 < 1 + dot x x := by linarith
  have hP : 0 < ∏ j, (1 + x j ^ 2) := Finset.prod_pos fun j _ => by positivity
  have hPle : ∏ j, (1 + x j ^ 2) ≤ (1 + dot x x) ^ d := by
    calc ∏ j, (1 + x j ^ 2) ≤ ∏ _j : Fin d, (1 + dot x x) :=
          Finset.prod_le_prod₀ (fun j _ => by positivity)
            fun j _ => by linarith [sq_apply_le_dot_self x j]
      _ = (1 + dot x x) ^ d := by simp
  have hmain : (1 + dot x x) ^ k * ∏ j, (1 + x j ^ 2) ≤ K * exp (F x) := by
    calc (1 + dot x x) ^ k * ∏ j, (1 + x j ^ 2)
        ≤ (1 + dot x x) ^ k * (1 + dot x x) ^ d :=
          mul_le_mul_of_nonneg_left hPle (pow_pos ht k).le
      _ = (1 + dot x x) ^ (k + d) := (pow_add _ _ _).symm
      _ ≤ K * exp (F x) := hKb _ _ hs (hFq x)
  have hdec : (1 + dot x x) ^ k * exp (-F x) ≤ K * (∏ j, (1 + x j ^ 2))⁻¹ := by
    rw [exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hP]
    exact hmain
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), Finset.prod_inv_distrib]
  calc |f x| * exp (-F x) ≤ C * (1 + dot x x) ^ k * exp (-F x) :=
        mul_le_mul_of_nonneg_right (hb x) (exp_pos _).le
    _ = C * ((1 + dot x x) ^ k * exp (-F x)) := by ring
    _ ≤ C * (K * (∏ j, (1 + x j ^ 2))⁻¹) := mul_le_mul_of_nonneg_left hdec hC
    _ = C * K * (∏ j, (1 + x j ^ 2))⁻¹ := by ring

/-- Polynomial bound for `|⟨v, x⟩|^r`, in the form required by `integrable_frame_mul`. -/
theorem abs_dot_rpow_le (v x : Vec d) {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : r ≤ k) :
    |dot v x| ^ r ≤ (1 + dot v v) ^ k * (1 + dot x x) ^ k := by
  have hv := dot_self_nonneg v
  have hx := dot_self_nonneg x
  have h1 : (1 : ℝ) ≤ (1 + dot v v) * (1 + dot x x) := by nlinarith
  have h2 : |dot v x| ≤ (1 + dot v v) * (1 + dot x x) := by
    have := dot_sq_le v x
    have hsq := sq_abs (dot v x)
    nlinarith [abs_nonneg (dot v x), sq_nonneg (|dot v x| - 1)]
  rw [← mul_pow, ← Real.rpow_natCast]
  exact (rpow_le_rpow (abs_nonneg _) h2 hr).trans (rpow_le_rpow_of_exponent_le h1 hk)

/-! ### Gibbs expectations -/

theorem gibbsExp_const_mul (F : Vec d → ℝ) (c : ℝ) (f : Vec d → ℝ) :
    gibbsExp F (fun x => c * f x) = c * gibbsExp F f := by
  simp only [gibbsExp, mul_assoc, integral_const_mul, mul_div_assoc]

theorem gibbsExp_add {F f g : Vec d → ℝ} (hf : Integrable fun x => f x * exp (-F x))
    (hg : Integrable fun x => g x * exp (-F x)) :
    gibbsExp F (fun x => f x + g x) = gibbsExp F f + gibbsExp F g := by
  simp only [gibbsExp, add_mul, integral_add hf hg, add_div]

theorem gibbsExp_sub {F f g : Vec d → ℝ} (hf : Integrable fun x => f x * exp (-F x))
    (hg : Integrable fun x => g x * exp (-F x)) :
    gibbsExp F (fun x => f x - g x) = gibbsExp F f - gibbsExp F g := by
  simp only [gibbsExp, sub_mul, integral_sub hf hg, sub_div]

theorem gibbsExp_sum {ι : Type*} (s : Finset ι) {F : Vec d → ℝ} {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, Integrable fun x => f i x * exp (-F x)) :
    gibbsExp F (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, gibbsExp F (f i) := by
  simp only [gibbsExp, Finset.sum_mul, integral_finsetSum s hf, Finset.sum_div]

theorem gibbsExp_nonneg {F f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ gibbsExp F f :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (hf x) (exp_pos _).le)
    (integral_nonneg fun _ => (exp_pos _).le)

theorem gibbsExp_mono {F f g : Vec d → ℝ} (hf : Integrable fun x => f x * exp (-F x))
    (hg : Integrable fun x => g x * exp (-F x)) (h : ∀ x, f x ≤ g x) :
    gibbsExp F f ≤ gibbsExp F g :=
  div_le_div_of_nonneg_right
    (integral_mono hf hg fun x => mul_le_mul_of_nonneg_right (h x) (exp_pos _).le)
    (integral_nonneg fun _ => (exp_pos _).le)

theorem gibbsExp_const {F : Vec d → ℝ} (hF : (∫ x, exp (-F x)) ≠ 0) (c : ℝ) :
    gibbsExp F (fun _ => c) = c := by
  simp only [gibbsExp, integral_const_mul]
  exact mul_div_cancel_right₀ c hF

end CommonAux

open CommonAux

theorem integrable_frame (p : ℝ) (hp : 0 < p) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) : Integrable fun x => exp (-frameEnergy p u w x) := by
  obtain ⟨c, hc, hge⟩ := exists_frameEnergy_ge hp hF
  simpa using integrable_mul_exp_neg_of_ge _ (measurable_frameEnergy p u w) hc
    (half_pos hp) hge (fun _ => 1) measurable_const 1 0 (fun _ => by simp)

/-- Polynomial growth is integrable against the Gibbs density. -/
theorem integrable_frame_mul (p : ℝ) (hp : 0 < p) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) (f : Vec d → ℝ) (hf : Measurable f) (C : ℝ) (k : ℕ)
    (hb : ∀ x, |f x| ≤ C * (1 + dot x x) ^ k) :
    Integrable fun x => f x * exp (-frameEnergy p u w x) := by
  obtain ⟨c, hc, hge⟩ := exists_frameEnergy_ge hp hF
  exact integrable_mul_exp_neg_of_ge _ (measurable_frameEnergy p u w) hc (half_pos hp) hge
    f hf C k hb

theorem frame_mass_pos (p : ℝ) (hp : 0 < p) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) : 0 < ∫ x, exp (-frameEnergy p u w x) := by
  exact integral_exp_pos (integrable_frame p hp hF)

/-- `‖x‖^p ≤ F x` for `p ≤ 2`. -/
theorem frameEnergy_ge (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 2) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) (x : Vec d) : dot x x ^ (p / 2) ≤ frameEnergy p u w x := by
  have hq : 0 < p / 2 := half_pos hp
  have hq1 : 0 ≤ 1 - p / 2 := by linarith
  rcases (dot_self_nonneg x).eq_or_lt with h0 | hS
  · rw [← h0, zero_rpow hq.ne']
    exact frameEnergy_nonneg p hF x
  · have hB : 0 < dot x x ^ (1 - p / 2) := rpow_pos_of_pos hS _
    refine le_of_mul_le_mul_left ?_ hB
    calc dot x x ^ (1 - p / 2) * dot x x ^ (p / 2) = dot x x := by
          rw [← rpow_add hS, sub_add_cancel, rpow_one]
      _ = ∑ i, w i * dot (u i) x ^ 2 := (frame_sum_sq hF x).symm
      _ ≤ ∑ i, w i * (dot x x ^ (1 - p / 2) * |dot (u i) x| ^ p) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hF.pos i).le
          rw [abs_rpow_eq_sq_rpow]
          have hle := frame_dot_sq_le hF i x
          rcases (sq_nonneg (dot (u i) x)).eq_or_lt with ha | ha
          · rw [← ha, zero_rpow hq.ne', mul_zero]
          · calc dot (u i) x ^ 2
                = (dot (u i) x ^ 2) ^ (1 - p / 2) * (dot (u i) x ^ 2) ^ (p / 2) := by
                  rw [← rpow_add ha, sub_add_cancel, rpow_one]
              _ ≤ dot x x ^ (1 - p / 2) * (dot (u i) x ^ 2) ^ (p / 2) :=
                  mul_le_mul_of_nonneg_right (rpow_le_rpow ha.le hle hq1)
                    (rpow_nonneg ha.le _)
      _ = dot x x ^ (1 - p / 2) * frameEnergy p u w x := by
          rw [frameEnergy, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring

set_option linter.unusedVariables false in
/-- If `G' ` is the derivative of `G` along `y` in the integral sense on every line,
then `∫ G' = 0`. -/
theorem integral_lineDeriv_eq_zero (y : Vec d) (G G' : Vec d → ℝ)
    (hm : Measurable G) (hm' : Measurable G') (hG : Integrable G) (hG' : Integrable G')
    (hftc : ∀ x, IntervalIntegrable (fun s : ℝ => G' (x + s • y)) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, G' (x + s • y) = G (x + y) - G x) :
    ∫ x, G' x = 0 := by
  have hmeas : Measurable fun z : ℝ × Vec d => G' (z.2 + z.1 • y) :=
    hm'.comp (measurable_snd.add (measurable_fst.smul measurable_const))
  have hint : Integrable (Function.uncurry fun (s : ℝ) (x : Vec d) => G' (x + s • y))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun s => hG'.comp_add_right (s • y), ?_⟩
    have hconst : (fun s : ℝ => ∫ x, ‖G' (x + s • y)‖) = fun _ => ∫ x, ‖G' x‖ :=
      funext fun s => integral_add_right_eq_self (fun x => ‖G' x‖) (s • y)
    rw [hconst]
    exact integrable_const _
  have hshift : ∀ s : ℝ, ∫ x, G' (x + s • y) = ∫ x, G' x :=
    fun s => integral_add_right_eq_self G' (s • y)
  calc ∫ x, G' x = ∫ s in (0 : ℝ)..1, ∫ x, G' (x + s • y) := by
        simp only [hshift, intervalIntegral.integral_const, sub_zero, one_smul]
    _ = ∫ x, ∫ s in (0 : ℝ)..1, G' (x + s • y) := by
        simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
        exact integral_integral_swap hint
    _ = ∫ x, G (x + y) - G x := integral_congr_ae (Filter.Eventually.of_forall fun x => (hftc x).2)
    _ = 0 := by rw [integral_sub (hG.comp_add_right y) hG, integral_add_right_eq_self G y, sub_self]

end GibbsLewis
