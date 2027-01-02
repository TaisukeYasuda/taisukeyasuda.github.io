import RidgeLewis.Basic

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

namespace GeomAux

/-! Scalar core of Lemma 2.7 and Lemma 2.8. All quantities are squared: `r i` stands for
`‖Xᵀ a i‖²`, `N` for `tr(Xᵀ M X)`, and `Xf` for `‖X‖_F²`. -/

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w r : Fin n → ℝ}

/-! ### Bookkeeping for real powers -/

theorem rr_eq {t x y z : ℝ} (ht : 0 ≤ t) (h : x * y = z) : (t ^ x) ^ y = t ^ z := by
  rw [← rpow_mul ht, h]

theorem rr_one {t x y : ℝ} (ht : 0 ≤ t) (h : x * y = 1) : (t ^ x) ^ y = t := by
  rw [rr_eq ht h, rpow_one]

theorem rmul_eq {t x y z : ℝ} (ht : 0 < t) (h : x + y = z) : t ^ x * t ^ y = t ^ z := by
  rw [← rpow_add ht, h]

theorem inv_exp (hp : 0 < p) : 2 / p * (p / 2) = 1 := by
  field_simp

theorem inv_exp' (hp : 0 < p) : p / 2 * (2 / p) = 1 := by
  field_simp

theorem theta_exp (hp : 0 < p) : theta p * (p / 2) = p / 2 - 1 := by
  unfold theta
  field_simp

theorem theta_exp' (hp : 0 < p) : 2 / p * (p / 2 - 1) = theta p := by
  unfold theta
  field_simp

theorem theta_exp'' (hp : 0 < p) : 2 / p * (1 - p / 2) = 2 / p - 1 := by
  field_simp

theorem sq_rpow {t : ℝ} (ht : 0 ≤ t) (p : ℝ) : (t ^ 2) ^ (p / 2) = t ^ p := by
  rw [← rpow_natCast t 2]
  exact rr_eq ht (by push_cast; ring)

theorem abs_rpow_eq (t p : ℝ) : |t| ^ p = (t ^ 2) ^ (p / 2) := by
  rw [← sq_rpow (abs_nonneg t), sq_abs]

theorem norm_rpow_eq (x : Vec d) (p : ℝ) : ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) :=
  (sq_rpow (norm_nonneg x) p).symm

theorem energy_eq (p : ℝ) (a : Fin n → Vec d) (x : Vec d) :
    energy p a x = ∑ i, (⟪a i, x⟫ ^ 2) ^ (p / 2) :=
  Finset.sum_congr rfl fun _ _ => abs_rpow_eq _ p

theorem split_lo {t : ℝ} (ht : 0 ≤ t) (p : ℝ) : t ^ (1 - p / 2) * t ^ (p / 2) = t := by
  rw [← rpow_of_add_eq (w := 1) ht one_ne_zero (by ring), rpow_one]

theorem split_hi {t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) : t ^ (p / 2 - 1) * t = t ^ (p / 2) := by
  rw [rpow_of_add_eq (w := p / 2) (y := p / 2 - 1) (z := 1) ht (by positivity) (by ring),
    rpow_one]

theorem ridge_rpow {Xf : ℝ} (hp : 0 < p) (hlam : 0 < lam) (hX : 0 ≤ Xf) :
    (rho p lam * Xf) ^ (p / 2) = lam * Xf ^ (p / 2) := by
  rw [mul_rpow (rho_pos hlam).le hX, rho_rpow hp hlam]

theorem mass_nonneg (hw : ∀ i, 0 < w i) : 0 ≤ mass w :=
  Finset.sum_nonneg fun i _ => (hw i).le

theorem gram_nonneg (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ ∑ i, w i ^ theta p * r i :=
  Finset.sum_nonneg fun i _ => mul_nonneg (rpow_nonneg (hw i).le _) (hr i)

theorem phi_nonneg (hr : ∀ i, 0 ≤ r i) : 0 ≤ ∑ i, r i ^ (p / 2) :=
  Finset.sum_nonneg fun i _ => rpow_nonneg (hr i) _

theorem tot_nonneg {N Xf : ℝ} (hlam : 0 < lam) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i)
    (hX : 0 ≤ Xf) (hN : N = (∑ i, w i ^ theta p * r i) + rho p lam * Xf) : 0 ≤ N := by
  rw [hN]
  exact add_nonneg (gram_nonneg hw hr) (mul_nonneg (rho_pos hlam).le hX)

/-! ### Lemma 2.7(a) -/

theorem row_aux {β wi t N : ℝ} (hp : 0 < p) (hβ : 0 ≤ β) (hw : 0 ≤ wi) (ht : 0 ≤ t)
    (hN : 0 ≤ N) (h : t ≤ β * wi ^ (2 / p) * N) :
    t ^ (p / 2) ≤ β ^ (p / 2) * wi * N ^ (p / 2) := by
  have h1 := rpow_le_rpow ht h (by positivity : 0 ≤ p / 2)
  have hw' : 0 ≤ wi ^ (2 / p) := rpow_nonneg hw _
  rwa [mul_rpow (mul_nonneg hβ hw') hN, mul_rpow hβ hw', rr_one hw (inv_exp hp)] at h1

/-! ### Lemma 2.7(b) -/

theorem pt_lo {B wi t : ℝ} (hp0 : 0 < p) (hp : p ≤ 2) (hB : 0 ≤ B) (hw : 0 < wi)
    (ht : 0 ≤ t) (h : t ≤ B * wi ^ (2 / p)) :
    wi ^ theta p * t ≤ B ^ (1 - p / 2) * t ^ (p / 2) := by
  have hw' : 0 ≤ wi ^ (2 / p) := rpow_nonneg hw.le _
  have hc : 0 ≤ wi ^ theta p := rpow_nonneg hw.le _
  have ht' : 0 ≤ t ^ (p / 2) := rpow_nonneg ht _
  have h1 := rpow_le_rpow ht h (by linarith : 0 ≤ 1 - p / 2)
  rw [mul_rpow hB hw', rr_eq hw.le (theta_exp'' hp0)] at h1
  have h2 : wi ^ theta p * wi ^ (2 / p - 1) = 1 := by
    rw [rmul_eq (z := 0) hw (by unfold theta; ring), rpow_zero]
  calc wi ^ theta p * t
      = wi ^ theta p * t ^ (1 - p / 2) * t ^ (p / 2) := by rw [mul_assoc, split_lo ht]
    _ ≤ wi ^ theta p * (B ^ (1 - p / 2) * wi ^ (2 / p - 1)) * t ^ (p / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) ht'
    _ = (wi ^ theta p * wi ^ (2 / p - 1)) * (B ^ (1 - p / 2) * t ^ (p / 2)) := by ring
    _ = B ^ (1 - p / 2) * t ^ (p / 2) := by rw [h2, one_mul]

theorem lo_aux {β N Xf : ℝ} (hp0 : 0 < p) (hp : p ≤ 2) (hlam : 0 < lam) (hβ : 0 ≤ β)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i) (hX : 0 ≤ Xf)
    (hN : N = (∑ i, w i ^ theta p * r i) + rho p lam * Xf)
    (hb : ∀ i, r i ≤ β * w i ^ (2 / p) * N) :
    N ^ (p / 2) ≤ 2 * β ^ (1 - p / 2) * (∑ i, r i ^ (p / 2)) + 2 * lam * Xf ^ (p / 2) := by
  have hN0 : 0 ≤ N := tot_nonneg hlam hw hr hX hN
  have hs0 : 0 < p / 2 := by positivity
  have hL : 0 ≤ 2 * β ^ (1 - p / 2) * (∑ i, r i ^ (p / 2)) :=
    mul_nonneg (mul_nonneg zero_le_two (rpow_nonneg hβ _)) (phi_nonneg hr)
  have hR : 0 ≤ 2 * lam * Xf ^ (p / 2) :=
    mul_nonneg (mul_nonneg zero_le_two hlam.le) (rpow_nonneg hX _)
  rcases hN0.eq_or_lt with h0 | hNpos
  · rw [← h0, zero_rpow hs0.ne']
    exact add_nonneg hL hR
  by_cases hcase : N ≤ 2 * ∑ i, w i ^ theta p * r i
  · have hG : ∑ i, w i ^ theta p * r i ≤ (β * N) ^ (1 - p / 2) * ∑ i, r i ^ (p / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ =>
        pt_lo hp0 hp (mul_nonneg hβ hN0) (hw i) (hr i) ?_
      calc r i ≤ β * w i ^ (2 / p) * N := hb i
        _ = β * N * w i ^ (2 / p) := by ring
    rw [mul_rpow hβ hN0] at hG
    have hpos : 0 < N ^ (1 - p / 2) := rpow_pos_of_pos hNpos _
    have key : N ^ (p / 2) ≤ 2 * β ^ (1 - p / 2) * (∑ i, r i ^ (p / 2)) := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc N ^ (1 - p / 2) * N ^ (p / 2) = N := split_lo hN0 p
        _ ≤ 2 * ∑ i, w i ^ theta p * r i := hcase
        _ ≤ 2 * (β ^ (1 - p / 2) * N ^ (1 - p / 2) * ∑ i, r i ^ (p / 2)) := by linarith
        _ = _ := by ring
    linarith
  · have hcase' : N ≤ 2 * (rho p lam * Xf) := by linarith [not_le.mp hcase]
    have hρX : 0 ≤ rho p lam * Xf := mul_nonneg (rho_pos hlam).le hX
    have h1 := rpow_le_rpow hN0 hcase' hs0.le
    rw [mul_rpow zero_le_two hρX, ridge_rpow hp0 hlam hX] at h1
    have h2 : (2 : ℝ) ^ (p / 2) ≤ 2 := rpow_le_self_of_one_le one_le_two (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hlam.le (rpow_nonneg hX (p / 2)))
    linarith

/-! ### Lemma 2.7(c) -/

theorem gram_aux (hp : 2 ≤ p) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i) :
    ∑ i, w i ^ theta p * r i ≤ mass w ^ theta p * (∑ i, r i ^ (p / 2)) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have h := holder_sum hp (fun i => (hw i).le) (t := fun i => r i ^ (p / 2))
    (fun i => rpow_nonneg (hr i) _)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [rr_one (hr i) (inv_exp' hp0)]

theorem add_rpow_le {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 1 ≤ s) :
    (A + B) ^ s ≤ (2 : ℝ) ^ (s - 1) * (A ^ s + B ^ s) := by
  have h : (1 / 2 * A + 1 / 2 * B) ^ s ≤ 1 / 2 * A ^ s + 1 / 2 * B ^ s :=
    (convexOn_rpow hs).2 (Set.mem_Ici.mpr hA) (Set.mem_Ici.mpr hB)
      (by norm_num) (by norm_num) (by norm_num)
  have hm : 0 ≤ 1 / 2 * A + 1 / 2 * B := by linarith
  have e1 : A + B = 2 * (1 / 2 * A + 1 / 2 * B) := by ring
  have h2 : 0 ≤ (2 : ℝ) ^ s := rpow_nonneg zero_le_two _
  rw [e1, mul_rpow zero_le_two hm, rpow_sub_one two_ne_zero]
  calc (2 : ℝ) ^ s * (1 / 2 * A + 1 / 2 * B) ^ s
      ≤ (2 : ℝ) ^ s * (1 / 2 * A ^ s + 1 / 2 * B ^ s) := mul_le_mul_of_nonneg_left h h2
    _ = _ := by ring

theorem hi_aux {N Xf : ℝ} (hp : 2 ≤ p) (hlam : 0 < lam)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i) (hX : 0 ≤ Xf)
    (hN : N = (∑ i, w i ^ theta p * r i) + rho p lam * Xf) :
    N ^ (p / 2) ≤
      2 ^ (p / 2 - 1) * (mass w ^ (p / 2 - 1) * (∑ i, r i ^ (p / 2)) + lam * Xf ^ (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hN0 : 0 ≤ N := tot_nonneg hlam hw hr hX hN
  have hW : 0 ≤ mass w := mass_nonneg hw
  have hΦ : 0 ≤ ∑ i, r i ^ (p / 2) := phi_nonneg hr
  have hW' : 0 ≤ mass w ^ theta p := rpow_nonneg hW _
  have hΦ' : 0 ≤ (∑ i, r i ^ (p / 2)) ^ (2 / p) := rpow_nonneg hΦ _
  have hA := mul_nonneg hW' hΦ'
  have hB : 0 ≤ rho p lam * Xf := mul_nonneg (rho_pos hlam).le hX
  have hle : N ≤ mass w ^ theta p * (∑ i, r i ^ (p / 2)) ^ (2 / p) + rho p lam * Xf := by
    rw [hN]
    exact add_le_add (gram_aux hp hw hr) le_rfl
  have h1 := (rpow_le_rpow hN0 hle (by linarith : 0 ≤ p / 2)).trans
    (add_rpow_le hA hB (by linarith))
  rwa [mul_rpow hW' hΦ', rr_eq hW (theta_exp hp0), rr_one hΦ (inv_exp hp0),
    ridge_rpow hp0 hlam hX] at h1

/-! ### Lemma 2.8(b) -/

theorem pt_hi {B wi t : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B) (hw : 0 < wi)
    (ht : 0 ≤ t) (h : t ≤ B * wi ^ (2 / p)) :
    t ^ (p / 2) ≤ B ^ (p / 2 - 1) * (wi ^ theta p * t) := by
  have hp0 : 0 < p := by linarith
  have hw' : 0 ≤ wi ^ (2 / p) := rpow_nonneg hw.le _
  have h1 := rpow_le_rpow ht h (by linarith : 0 ≤ p / 2 - 1)
  rw [mul_rpow hB hw', rr_eq hw.le (theta_exp' hp0)] at h1
  rw [← split_hi hp0 ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 ht

theorem energy_le_aux {N Xf : ℝ} (hp : 2 ≤ p) (hlam : 0 < lam)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i) (hX : 0 ≤ Xf)
    (hN : N = (∑ i, w i ^ theta p * r i) + rho p lam * Xf)
    (hb : ∀ i, r i ≤ N * w i ^ (2 / p)) :
    (∑ i, r i ^ (p / 2)) + lam * Xf ^ (p / 2) ≤ N ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have hN0 : 0 ≤ N := tot_nonneg hlam hw hr hX hN
  have hB : 0 ≤ rho p lam * Xf := mul_nonneg (rho_pos hlam).le hX
  have h1 : ∑ i, r i ^ (p / 2) ≤ N ^ (p / 2 - 1) * ∑ i, w i ^ theta p * r i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => pt_hi hp hN0 (hw i) (hr i) (hb i)
  have h2 : lam * Xf ^ (p / 2) ≤ N ^ (p / 2 - 1) * (rho p lam * Xf) := by
    rw [← ridge_rpow hp0 hlam hX, ← split_hi hp0 hB]
    refine mul_le_mul_of_nonneg_right (rpow_le_rpow hB ?_ (by linarith)) hB
    rw [hN]
    exact le_add_of_nonneg_left (gram_nonneg hw hr)
  calc (∑ i, r i ^ (p / 2)) + lam * Xf ^ (p / 2)
      ≤ N ^ (p / 2 - 1) * (∑ i, w i ^ theta p * r i) + N ^ (p / 2 - 1) * (rho p lam * Xf) :=
        add_le_add h1 h2
    _ = N ^ (p / 2 - 1) * N := by rw [← mul_add, ← hN]
    _ = N ^ (p / 2) := split_hi hp0 hN0

/-! ### Interface with vectors -/

theorem p_pos (hs : Setting p lam a) : 0 < p := lt_of_lt_of_le one_pos hs.one_le

theorem quad_nonneg (hlam : 0 < lam) (hw : ∀ i, 0 < w i) (x : Vec d) :
    0 ≤ quad (M p lam a w) x :=
  tot_nonneg hlam hw (fun _ => sq_nonneg _) (sq_nonneg _) (quad_M p lam a w x)

theorem ridge_M (hlam : 0 < lam) (hw : ∀ i, 0 < w i) :
    IsRidge (rho p lam) (M p lam a w) :=
  isRidge_gram (fun i => rpow_nonneg (hw i).le _) a (rho_pos hlam)

theorem sq_inner_bound {β : ℝ} (hlam : 0 < lam) (h : IsOneSided p lam β a w) (i : Fin n)
    (x : Vec d) : ⟪a i, x⟫ ^ 2 ≤ β * w i ^ (2 / p) * quad (M p lam a w) x :=
  ((ridge_M hlam h.pos).sq_inner_le (a i) x).trans
    (mul_le_mul_of_nonneg_right (h.q_le i) (quad_nonneg hlam h.pos x))

theorem theta_nonpos (hp0 : 0 < p) (hp : p ≤ 2) : theta p ≤ 0 := by
  unfold theta
  have : 1 ≤ 2 / p := (one_le_div₀ hp0).mpr hp
  linarith

end GeomAux

open GeomAux

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

/-- Lemma 2.7(a) for vector queries. -/
theorem geom_row (hs : Setting p lam a) {β : ℝ} (hβ : 1 ≤ β) (h : IsOneSided p lam β a w)
    (i : Fin n) (x : Vec d) :
    |⟪a i, x⟫| ^ p ≤ β ^ (p / 2) * w i * quad (M p lam a w) x ^ (p / 2) := by
  rw [abs_rpow_eq]
  exact row_aux (p_pos hs) (by linarith) (h.pos i).le (sq_nonneg _)
    (quad_nonneg hs.lam_pos h.pos x) (sq_inner_bound hs.lam_pos h i x)

/-- Lemma 2.7(b) for vector queries. -/
theorem geom_le_two (hs : Setting p lam a) (hp : p ≤ 2) {β : ℝ} (hβ : 1 ≤ β)
    (h : IsOneSided p lam β a w) (x : Vec d) :
    quad (M p lam a w) x ^ (p / 2) ≤
      2 * β ^ (1 - p / 2) * energy p a x + 2 * lam * ‖x‖ ^ p := by
  rw [energy_eq, norm_rpow_eq]
  exact lo_aux (p_pos hs) hp hs.lam_pos (by linarith) h.pos (fun _ => sq_nonneg _)
    (sq_nonneg _) (quad_M p lam a w x) (fun i => sq_inner_bound hs.lam_pos h i x)

set_option linter.unusedVariables false in
/-- Lemma 2.7(c), first claim, for vector queries. -/
theorem geom_gram (hs : Setting p lam a) (hp : 2 ≤ p) (hw : ∀ i, 0 < w i) (x : Vec d) :
    quad (G p a w) x ≤ mass w ^ theta p * energy p a x ^ (2 / p) := by
  rw [energy_eq, G, quad_gram]
  exact gram_aux hp hw (fun _ => sq_nonneg _)

/-- Lemma 2.7(c), second claim, for vector queries. -/
theorem geom_ge_two (hs : Setting p lam a) (hp : 2 ≤ p) (hw : ∀ i, 0 < w i) (x : Vec d) :
    quad (M p lam a w) x ^ (p / 2) ≤
      2 ^ (p / 2 - 1) * (mass w ^ (p / 2 - 1) * energy p a x + lam * ‖x‖ ^ p) := by
  rw [energy_eq, norm_rpow_eq]
  exact hi_aux hp hs.lam_pos hw (fun _ => sq_nonneg _) (sq_nonneg _) (quad_M p lam a w x)

/-- Lemma 2.7 for matrix queries `X`, given by its columns. -/
theorem geom_matrix {l : ℕ} (hs : Setting p lam a) {β : ℝ} (hβ : 1 ≤ β)
    (h : IsOneSided p lam β a w) (X : Fin l → Vec d) :
    let r := fun i => ∑ j, ⟪a i, X j⟫ ^ 2
    let N := ∑ j, quad (M p lam a w) (X j)
    let Φ := ∑ i, r i ^ (p / 2)
    let Xf := ∑ j, ‖X j‖ ^ 2
    (∀ i, r i ^ (p / 2) ≤ β ^ (p / 2) * w i * N ^ (p / 2)) ∧
    (p ≤ 2 → N ^ (p / 2) ≤ 2 * β ^ (1 - p / 2) * Φ + 2 * lam * Xf ^ (p / 2)) ∧
    (2 ≤ p → N ^ (p / 2) ≤
      2 ^ (p / 2 - 1) * (mass w ^ (p / 2 - 1) * Φ + lam * Xf ^ (p / 2))) := by
  intro r N Φ Xf
  have hβ0 : 0 ≤ β := by linarith
  have hr : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hX : 0 ≤ Xf := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hN : N = (∑ i, w i ^ theta p * r i) + rho p lam * Xf := by
    simp only [N, r, Xf, quad_M, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hb : ∀ i, r i ≤ β * w i ^ (2 / p) * N := by
    intro i
    simp only [N, r, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sq_inner_bound hs.lam_pos h i (X j)
  exact ⟨fun i => row_aux (p_pos hs) hβ0 (h.pos i).le (hr i)
      (tot_nonneg hs.lam_pos h.pos hr hX hN) (hb i),
    fun hp => lo_aux (p_pos hs) hp hs.lam_pos hβ0 h.pos hr hX hN hb,
    fun hp => hi_aux hp hs.lam_pos h.pos hr hX hN⟩

/-- Lemma 2.8(a). -/
theorem dom_le_two (hs : Setting p lam a) (hp : p ≤ 2) {β : ℝ} (hβ : 1 ≤ β)
    (h : IsOneSided p lam β a w) {lam' : ℝ} (hl : lam ≤ lam') {ws : Fin n → ℝ}
    (hws : IsRLW p lam' a ws) (i : Fin n) : ws i ≤ β * w i := by
  have hp0 := p_pos hs
  have hlam' : 0 < lam' := lt_of_lt_of_le hs.lam_pos hl
  have hs' : Setting p lam' a := ⟨hs.one_le, hlam', hs.ne_zero⟩
  have hθ := theta_nonpos hp0 hp
  -- `ζ` is the largest ratio `ws k / w k`, attained at `j`.
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image univ (fun k => ws k / w k) ⟨i, mem_univ i⟩
  set ζ := ws j / w j with hζdef
  have hζk : ∀ k, ws k ≤ ζ * w k := fun k => (div_le_iff₀ (h.pos k)).mp (hj k (mem_univ k))
  have hζj : ws j = ζ * w j := (div_mul_cancel₀ _ (h.pos j).ne').symm
  suffices hζβ : ζ ≤ β from
    (hζk i).trans (mul_le_mul_of_nonneg_right hζβ (h.pos i).le)
  rcases le_or_gt ζ 1 with hζ | hζ
  · exact hζ.trans hβ
  have hζ0 : 0 < ζ := by linarith
  have hc1 : 1 ≤ ζ ^ (2 / p - 1) := one_le_rpow hζ.le (by unfold theta at hθ; linarith)
  have hc0 : 0 < ζ ^ (2 / p - 1) := by linarith
  have hcoef : ∀ k, w k ^ theta p ≤ ζ ^ (2 / p - 1) * ws k ^ theta p := by
    intro k
    have h1 : (ζ * w k) ^ theta p ≤ ws k ^ theta p :=
      rpow_le_rpow_of_nonpos (hws.pos k) (hζk k) hθ
    have h2 : ζ ^ (2 / p - 1) * ζ ^ theta p = 1 := by
      rw [rmul_eq (z := 0) hζ0 (by unfold theta; ring), rpow_zero]
    calc w k ^ theta p = ζ ^ (2 / p - 1) * (ζ * w k) ^ theta p := by
          rw [mul_rpow hζ0.le (h.pos k).le, ← mul_assoc, h2, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc0.le
  have hρ : rho p lam ≤ ζ ^ (2 / p - 1) * rho p lam' :=
    (rpow_le_rpow hs.lam_pos.le hl (by positivity : 0 ≤ 2 / p)).trans
      (le_mul_of_one_le_left (rho_pos hlam').le hc1)
  have hquad : ∀ x, quad (M p lam a w) x ≤ ζ ^ (2 / p - 1) * quad (M p lam' a ws) x := by
    intro x
    rw [quad_M, quad_M, mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcoef k) (sq_nonneg _)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hρ (sq_nonneg _)
  have hq : q p lam' a ws j ≤ ζ ^ (2 / p - 1) * q p lam a w j :=
    invQuad_le_mul (ridge_M hs.lam_pos h.pos) (ridge_M hlam' hws.pos) hc0 hquad (a j)
  have hwj : 0 < w j ^ (2 / p) := rpow_pos_of_pos (h.pos j) _
  have hsplit : ζ ^ (2 / p) = ζ * ζ ^ (2 / p - 1) := by
    rw [rpow_sub_one hζ0.ne']
    field_simp
  refine le_of_mul_le_mul_right ?_ (mul_pos hc0 hwj)
  calc ζ * (ζ ^ (2 / p - 1) * w j ^ (2 / p)) = ws j ^ (2 / p) := by
        rw [hζj, mul_rpow hζ0.le (h.pos j).le, hsplit, mul_assoc]
    _ = q p lam' a ws j := (hws.q_eq hs' j).symm
    _ ≤ ζ ^ (2 / p - 1) * q p lam a w j := hq
    _ ≤ ζ ^ (2 / p - 1) * (β * w j ^ (2 / p)) := mul_le_mul_of_nonneg_left (h.q_le j) hc0.le
    _ = _ := by ring

theorem dom_gram (hs : Setting p lam a) (hp : p ≤ 2) (h : IsOneSided p lam 1 a w)
    {ws : Fin n → ℝ} (hws : IsRLW p lam a ws) : Loewner (G p a w) (G p a ws) := by
  intro x
  rw [G, G, quad_gram, quad_gram]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : ws i ≤ w i := by simpa using dom_le_two hs hp le_rfl h le_rfl hws i
  exact rpow_le_rpow_of_nonpos (hws.pos i) h1 (theta_nonpos (p_pos hs) hp)

/-- Lemma 2.8(b). -/
theorem dom_gt_two (hs : Setting p lam a) (hp : 2 < p) {β : ℝ} (hβ : 1 ≤ β)
    (h : IsOneSided p lam β a w) {ws : Fin n → ℝ} (hws : IsRLW p lam a ws) (i : Fin n) :
    ws i ≤ β ^ (p / 2) * 2 ^ (p / 2 - 1) * max (mass w) 1 ^ (p / 2 - 1) * w i := by
  have hp0 := p_pos hs
  have hβ0 : 0 ≤ β := by linarith
  have hA := ridge_M (p := p) (a := a) hs.lam_pos hws.pos
  -- The query `x = M_*⁻¹ a i`, on which `xᵀ M_* x = ⟨a i, x⟩ = q i`.
  set x := app (M p lam a ws)⁻¹ (a i) with hx
  set Q := q p lam a ws i with hQ
  have hQx : Q = quad (M p lam a ws) x := hA.invQuad_eq (a i)
  have hQi : ⟪a i, x⟫ = Q := rfl
  have hQ0 : 0 < Q := by rw [hQ, hws.q_eq hs i]; exact rpow_pos_of_pos (hws.pos i) _
  have hQs : Q ^ (p / 2) = ws i := (hws.fixed i).symm
  have hQs0 : 0 < Q ^ (p / 2) := rpow_pos_of_pos hQ0 _
  have hr : ∀ j, 0 ≤ ⟪a j, x⟫ ^ 2 := fun j => sq_nonneg _
  have hX : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  -- In the frame of `ws`, `Φ x + λ ‖x‖^p ≤ Q^(p/2)`.
  have hE : (∑ j, (⟪a j, x⟫ ^ 2) ^ (p / 2)) + lam * (‖x‖ ^ 2) ^ (p / 2) ≤ Q ^ (p / 2) := by
    refine energy_le_aux hp.le hs.lam_pos hws.pos hr hX (hQx.trans (quad_M p lam a ws x))
      fun j => ?_
    have h1 : ⟪a j, x⟫ ^ 2 ≤ q p lam a ws j * quad (M p lam a ws) x := hA.sq_inner_le (a j) x
    rwa [hws.q_eq hs j, ← hQx, mul_comm] at h1
  have hrow := row_aux (p_pos hs) hβ0 (h.pos i).le (hr i)
    (quad_nonneg hs.lam_pos h.pos x) (sq_inner_bound hs.lam_pos h i x)
  have hlhs : (⟪a i, x⟫ ^ 2) ^ (p / 2) = ws i * Q ^ (p / 2) := by
    rw [hQi, sq, mul_rpow hQ0.le hQ0.le, ← hQs]
  rw [hlhs] at hrow
  have hhi := hi_aux hp.le hs.lam_pos h.pos hr hX (quad_M p lam a w x)
  -- Compare with `K = max W 1`.
  have he : 0 ≤ p / 2 - 1 := by linarith
  have hK1 : 1 ≤ max (mass w) 1 ^ (p / 2 - 1) := one_le_rpow (le_max_right _ _) he
  have hK0 : 0 ≤ max (mass w) 1 ^ (p / 2 - 1) := by linarith
  have hWK : mass w ^ (p / 2 - 1) ≤ max (mass w) 1 ^ (p / 2 - 1) :=
    rpow_le_rpow (mass_nonneg h.pos) (le_max_left _ _) he
  have hsum : mass w ^ (p / 2 - 1) * (∑ j, (⟪a j, x⟫ ^ 2) ^ (p / 2)) +
      lam * (‖x‖ ^ 2) ^ (p / 2) ≤ max (mass w) 1 ^ (p / 2 - 1) * Q ^ (p / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hE hK0)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hWK (phi_nonneg hr))
      (le_mul_of_one_le_left (mul_nonneg hs.lam_pos.le (rpow_nonneg hX _)) hK1)
  have h2 : 0 ≤ (2 : ℝ) ^ (p / 2 - 1) := rpow_nonneg zero_le_two _
  have hbw : 0 ≤ β ^ (p / 2) * w i := mul_nonneg (rpow_nonneg hβ0 _) (h.pos i).le
  have hfin := hhi.trans (mul_le_mul_of_nonneg_left hsum h2)
  refine le_of_mul_le_mul_right ?_ hQs0
  calc ws i * Q ^ (p / 2) ≤ β ^ (p / 2) * w i * quad (M p lam a w) x ^ (p / 2) := hrow
    _ ≤ β ^ (p / 2) * w i *
        ((2 : ℝ) ^ (p / 2 - 1) * (max (mass w) 1 ^ (p / 2 - 1) * Q ^ (p / 2))) :=
        mul_le_mul_of_nonneg_left hfin hbw
    _ = _ := by ring

end RidgeLewis
