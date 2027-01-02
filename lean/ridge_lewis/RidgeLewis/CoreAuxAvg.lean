import RidgeLewis.CoreAuxDual

namespace RidgeLewis.CoreAux

open Real Finset Module MeasureTheory
open scoped RealInnerProductSpace

variable {n d : ℕ}

/-! ### Integrable majorants -/

/-- `f` is integrable with integral at most `B`. -/
structure Maj (A : Averaging d) (f : Vec d → ℝ) (B : ℝ) : Prop where
  int : Integrable f A.μ
  le : ∫ g, f g ∂A.μ ≤ B

theorem int_const (A : Averaging d) (c : ℝ) : ∫ _ : Vec d, c ∂A.μ = c := by
  have := A.prob
  simp

theorem cont_inner (z : Vec d) : Continuous fun g : Vec d => ⟪z, g⟫ :=
  continuous_const.inner continuous_id

theorem sq_inner_le_norm (z g : Vec d) : ⟪z, g⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖g‖ ^ 2 := by
  have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z g) 2
  rwa [sq_abs, mul_pow] at this

theorem int_of_le {μ : Measure (Vec d)} {f h : Vec d → ℝ} (hh : Integrable h μ)
    (hc : Continuous f) (h0 : ∀ g, 0 ≤ f g) (h1 : ∀ g, f g ≤ h g) : Integrable f μ :=
  hh.mono' hc.aestronglyMeasurable (ae_of_all _ fun g => by
    rw [Real.norm_of_nonneg (h0 g)]; exact h1 g)

theorem int_sq (A : Averaging d) (z : Vec d) : Integrable (fun g => ⟪z, g⟫ ^ 2) A.μ :=
  int_of_le (A.integrable.const_mul (‖z‖ ^ 2)) ((cont_inner z).pow 2)
    (fun _ => sq_nonneg _) (sq_inner_le_norm z)

theorem int_abs (A : Averaging d) (z : Vec d) : Integrable (fun g => |⟪z, g⟫|) A.μ := by
  have := A.prob
  refine int_of_le ((int_sq A z).add (integrable_const (1 : ℝ))) (cont_inner z).abs
    (fun _ => abs_nonneg _) fun g => ?_
  change |⟪z, g⟫| ≤ ⟪z, g⟫ ^ 2 + 1
  nlinarith [sq_abs ⟪z, g⟫, sq_nonneg (|⟪z, g⟫| - 1)]

namespace Maj

variable {A : Averaging d} {f h : Vec d → ℝ} {B B' : ℝ}

theorem mono (hf : Maj A f B) (hB : B ≤ B') : Maj A f B' := ⟨hf.int, hf.le.trans hB⟩

theorem const (A : Averaging d) (c : ℝ) : Maj A (fun _ => c) c := by
  have := A.prob
  exact ⟨integrable_const c, (int_const A c).le⟩

theorem add (hf : Maj A f B) (hh : Maj A h B') : Maj A (fun g => f g + h g) (B + B') :=
  ⟨hf.int.add hh.int, by rw [integral_add hf.int hh.int]; exact add_le_add hf.le hh.le⟩

theorem mul (hf : Maj A f B) {c : ℝ} (hc : 0 ≤ c) : Maj A (fun g => c * f g) (c * B) :=
  ⟨hf.int.const_mul c, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.le hc⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → Vec d → ℝ} {B : ι → ℝ}
    (hf : ∀ i, Maj A (f i) (B i)) : Maj A (fun g => ∑ i, f i g) (∑ i, B i) :=
  ⟨integrable_finsetSum _ fun i _ => (hf i).int, by
    rw [integral_finsetSum _ fun i _ => (hf i).int]
    exact sum_le_sum fun i _ => (hf i).le⟩

theorem of_le (hh : Maj A h B) (hc : Continuous f) (h0 : ∀ g, 0 ≤ f g)
    (h1 : ∀ g, f g ≤ h g) : Maj A f B :=
  ⟨int_of_le hh.int hc h0 h1, (integral_mono (int_of_le hh.int hc h0 h1) hh.int h1).trans hh.le⟩

theorem congr (hf : Maj A f B) (e : ∀ g, f g = h g) : Maj A h B := by
  rwa [← funext e]

theorem sq (A : Averaging d) (z : Vec d) :
    Maj A (fun g => ⟪z, g⟫ ^ 2) (4 * A.c ^ 2 * ‖z‖ ^ 2) := ⟨int_sq A z, A.second z⟩

end Maj

/-! ### Geometry -/

/-- `X g = P_H g - P_F g`. -/
noncomputable def xop (H F : Subspace d) (g : Vec d) : Vec d :=
  H.starProjection g - F.starProjection g

theorem inner_resid (F : Subspace d) (u g : Vec d) : ⟪resid F u, g⟫ = ⟪u, resid F g⟫ := by
  unfold resid
  rw [inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]

theorem inner_xop (H F : Subspace d) (u g : Vec d) : ⟪u, xop H F g⟫ = ⟪xop H F u, g⟫ := by
  unfold xop
  rw [inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right,
    Submodule.inner_starProjection_left_eq_right]

theorem split_inner (H F : Subspace d) (u g : Vec d) :
    ⟪resid F u, g⟫ = ⟪u, xop H F g⟫ + ⟪resid H u, g⟫ := by
  rw [inner_resid, inner_resid H, ← inner_add_right]
  congr 1
  unfold xop resid
  abel

theorem norm_xop_le (H F : Subspace d) (u : Vec d) :
    ‖xop H F u‖ ≤ ‖resid F u‖ + ‖resid H u‖ := by
  have : xop H F u = resid F u - resid H u := by unfold xop resid; abel
  rw [this]
  exact norm_sub_le _ _

theorem cont_xop (H F : Subspace d) : Continuous (xop H F) :=
  H.starProjection.continuous.sub F.starProjection.continuous

theorem maj_proj (A : Averaging d) (F : Subspace d) :
    Maj A (fun g => ‖F.starProjection g‖ ^ 2) (4 * A.c ^ 2 * dim F) := by
  let e := stdOrthonormalBasis ℝ F
  have h := Maj.sum (A := A) fun j => Maj.sq A (e j : Vec d)
  have hn : ∀ j, ‖(e j : Vec d)‖ = 1 := fun j => e.norm_eq_one j
  simp only [hn, one_pow, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine (h.congr fun g => ?_).mono (le_of_eq (by unfold dim; ring))
  have := OrthonormalBasis.sum_sq_inner_right e (F.orthogonalProjectionOnto g)
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at this
  rw [this]
  rfl

theorem maj_xop (A : Averaging d) (H F : Subspace d) :
    Maj A (fun g => ‖xop H F g‖ ^ 2) (8 * A.c ^ 2 * (dim H + dim F)) := by
  have h := ((maj_proj A H).add (maj_proj A F)).mul (c := 2) (by norm_num)
  refine (h.of_le ((cont_xop H F).norm.pow 2) (fun _ => sq_nonneg _) fun g => ?_).mono
    (le_of_eq (by ring))
  show ‖xop H F g‖ ^ 2 ≤ 2 * (‖H.starProjection g‖ ^ 2 + ‖F.starProjection g‖ ^ 2)
  have h1 : ‖xop H F g‖ ≤ ‖H.starProjection g‖ + ‖F.starProjection g‖ := norm_sub_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖H.starProjection g‖ - ‖F.starProjection g‖)]

theorem maj_phi (A : Averaging d) (u : Fin n → Vec d) :
    Maj A (fun g => (∑ i, |⟪u i, g⟫|) ^ 2) (4 * A.c ^ 2 * (∑ i, ‖u i‖) ^ 2) := by
  have hU : 0 ≤ ∑ i, ‖u i‖ := sum_nonneg fun _ _ => norm_nonneg _
  have h := (Maj.sum (A := A) fun i => (Maj.sq A (u i)).mul (inv_nonneg.2 (norm_nonneg (u i)))).mul hU
  have hc : Continuous fun g : Vec d => (∑ i, |⟪u i, g⟫|) ^ 2 :=
    (continuous_finsetSum _ fun i _ => (cont_inner (u i)).abs).pow 2
  refine (h.of_le hc (fun _ => sq_nonneg _) fun g => ?_).mono (le_of_eq ?_)
  · refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => norm_nonneg (u i))
      (fun i _ => by positivity) fun i _ => ?_
    rw [sq_abs]
    rcases eq_or_ne ‖u i‖ 0 with h0 | h0
    · have : u i = 0 := norm_eq_zero.1 h0
      simp [this]
    · rw [mul_inv_cancel_left₀ h0]
  · have : ∑ i, ‖u i‖⁻¹ * (4 * A.c ^ 2 * ‖u i‖ ^ 2) = 4 * A.c ^ 2 * ∑ i, ‖u i‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases eq_or_ne ‖u i‖ 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [this]; ring

/-! ### The error in one direction -/

theorem cont_err (pr : Fin n → ℝ) (s : Fin n → Bool) (r : Fin n → Vec d) :
    Continuous fun g => err pr s fun i => ⟪r i, g⟫ :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_const.mul (cont_inner (r i)).abs)

theorem int_err (A : Averaging d) (pr : Fin n → ℝ) (s : Fin n → Bool) (r : Fin n → Vec d) :
    Integrable (fun g => err pr s fun i => ⟪r i, g⟫) A.μ :=
  integrable_finsetSum _ fun i _ => ((int_abs A (r i)).const_mul _).const_mul _

theorem integral_err (A : Averaging d) (pr : Fin n → ℝ) (s : Fin n → Bool)
    (r : Fin n → Vec d) :
    ∫ g, err pr s (fun i => ⟪r i, g⟫) ∂A.μ = A.c * err pr s fun i => ‖r i‖ := by
  unfold err
  rw [integral_finsetSum _ fun i _ => ((int_abs A (r i)).const_mul _).const_mul _, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, A.norm_eq, abs_norm]
  ring

theorem int_ratio (A : Averaging d) (pr : Fin n → ℝ) (s : Fin n → Bool) (r : Fin n → Vec d)
    {D : Vec d → ℝ} {R0 : ℝ} (hR0 : 0 < R0) (hD : ∀ g, R0 ≤ D g) (hc : Continuous D) :
    Integrable (fun g => err pr s (fun i => ⟪r i, g⟫) ^ 2 / D g) A.μ := by
  let κ : Fin n → ℝ := fun i => (bernWeight pr s i - 1) * mask pr i
  have hmaj : Integrable (fun g => R0⁻¹ * ((n : ℝ) * ∑ i, κ i ^ 2 * ⟪r i, g⟫ ^ 2)) A.μ :=
    ((integrable_finsetSum _ fun i _ => (int_sq A (r i)).const_mul (κ i ^ 2)).const_mul
      _).const_mul _
  have hpos : ∀ g, 0 < D g := fun g => lt_of_lt_of_le hR0 (hD g)
  refine int_of_le hmaj (((cont_err pr s r).pow 2).div hc fun g => (hpos g).ne')
    (fun g => div_nonneg (sq_nonneg _) (hpos g).le) fun g => ?_
  rw [← div_eq_inv_mul]
  refine div_le_div₀ ?_ ?_ hR0 (hD g)
  · positivity
  · have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => κ i * |⟪r i, g⟫|)
    simp only [card_univ, Fintype.card_fin, mul_pow, sq_abs] at h
    have e : err pr s (fun i => ⟪r i, g⟫) = ∑ i, κ i * |⟪r i, g⟫| :=
      sum_congr rfl fun i _ => by simp only [κ]; ring
    rw [e]; exact h

/-! ### Abstract AM-GM reduction -/

theorem amgm {E D t : ℝ} (hD : 0 < D) (ht : 0 < t) : |E| ≤ t⁻¹ * (E ^ 2 / D) + t * D := by
  have h : 0 ≤ (|E| - t * D) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at h
  have e : t⁻¹ * (E ^ 2 / D) + t * D = (E ^ 2 + (t * D) ^ 2) / (t * D) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg E) (mul_pos ht hD).le]

theorem reduce_one {A : Averaging d} {E D : Vec d → ℝ} {e cst ε K : ℝ}
    (hcst : 0 < cst) (hε : 0 < ε) (hK : 0 < K)
    (hE : Integrable E A.μ) (hint : ∫ g, E g ∂A.μ = A.c * e)
    (hD : ∀ g, 0 < D g) (hM : Maj A D (K * (A.c * cst) ^ 2))
    (hI : Integrable (fun g => E g ^ 2 / D g) A.μ)
    (hle : ∫ g, E g ^ 2 / D g ∂A.μ ≤ ε ^ 2 / (4 * K)) : |e| ≤ ε * cst := by
  have hc := A.c_pos
  set S := A.c * cst with hS
  have hS0 : 0 < S := by positivity
  set t := ε / (2 * K * S) with ht
  have ht0 : 0 < t := by positivity
  have hR : Maj A (fun g => E g ^ 2 / D g) (ε ^ 2 / (4 * K)) := ⟨hI, hle⟩
  have hmaj := (hR.mul (inv_nonneg.2 ht0.le)).add (hM.mul ht0.le)
  have h1 : |A.c * e| ≤ t⁻¹ * (ε ^ 2 / (4 * K)) + t * (K * S ^ 2) := by
    rw [← hint]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hE.abs hmaj.int fun g => amgm (hD g) ht0).trans hmaj.le)
  have h2 : t⁻¹ * (ε ^ 2 / (4 * K)) + t * (K * S ^ 2) = A.c * (ε * cst) := by
    rw [ht, hS]; field_simp; ring
  rw [h2, abs_mul, abs_of_pos hc] at h1
  exact le_of_mul_le_mul_left h1 hc

end RidgeLewis.CoreAux
