import RidgeLewis.Basic

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

namespace MassAux

theorem p_pos (hs : Setting p lam a) : 0 < p := by linarith [hs.one_le]

theorem bp_nonneg (p : ℝ) : 0 ≤ bp p := le_trans zero_le_one (le_max_left _ _)

theorem dim_nonneg (F : Subspace d) : 0 ≤ dim F := Nat.cast_nonneg _

/-- The cost of one row in ridge units. -/
theorem t_rpow (hs : Setting p lam a) (F : Subspace d) (i : Fin n) :
    (‖resid F (a i)‖ ^ p / lam) ^ (2 / p) = ‖resid F (a i)‖ ^ 2 / rho p lam := by
  rw [← sq_div_rho_rpow (p_pos hs) hs.lam_pos (norm_nonneg _)]
  exact rpow_half_two_div (p_pos hs) (div_nonneg (sq_nonneg _) (rho_pos hs.lam_pos).le)

theorem sum_t (p lam : ℝ) (a : Fin n → Vec d) (F : Subspace d) :
    ∑ i, ‖resid F (a i)‖ ^ p / lam = cost p a F / lam := by
  rw [cost, Finset.sum_div]

/-- (4) summed over the rows. -/
theorem split_rows (hs : Setting p lam a) (hw : ∀ i, 0 < w i) (F : Subspace d) :
    ∃ o : Fin n → ℝ, (∀ i, o i ≤ tau p lam a w i) ∧
      (∀ i, o i ≤ w i ^ theta p * (‖resid F (a i)‖ ^ p / lam) ^ (2 / p)) ∧
      ∑ i, (tau p lam a w i - o i) ≤ dim F := by
  have hA := isRidge_M (p := p) hs.lam_pos a w fun i => (hw i).le
  have hρ : 0 < rho p lam := rho_pos hs.lam_pos
  obtain ⟨e, he, hsplit⟩ := exists_split hA F
  refine ⟨fun i => w i ^ theta p * (q p lam a w i - ∑ j, ⟪a i, e j⟫ ^ 2), fun i => ?_,
    fun i => ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hw i).le _)
    have : 0 ≤ ∑ j, ⟪a i, e j⟫ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  · rw [t_rpow hs]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hw i).le _)
    rw [le_div_iff₀' hρ]
    exact (hsplit (a i)).2
  · have h1 : ∀ i, tau p lam a w i - w i ^ theta p * (q p lam a w i - ∑ j, ⟪a i, e j⟫ ^ 2) =
        ∑ j, w i ^ theta p * ⟪a i, e j⟫ ^ 2 := by
      intro i
      rw [← Finset.mul_sum, tau]
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, w i ^ theta p * ⟪a i, e j⟫ ^ 2 ≤ ∑ _j : Fin (finrank ℝ F), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h2 : quad (M p lam a w) (e j) = 1 := by
            rw [quad, he]
            simp
          rw [quad_M] at h2
          have := mul_nonneg hρ.le (sq_nonneg ‖e j‖)
          linarith
      _ = dim F := by simp [dim]

theorem le_opt_div {W A : ℝ} {k : ℕ} (hs : Setting p lam a) (hA : 0 ≤ A)
    (h : ∀ F : Subspace d, finrank ℝ F ≤ k → W ≤ A * dim F + cost p a F / lam) :
    W ≤ A * k + opt p a k / lam := by
  have := le_opt (p := p) (a := a) (k := k) (W := W) (B := lam⁻¹) hA
    (inv_nonneg.mpr hs.lam_pos.le) fun F hF => by
      rw [← div_eq_inv_mul]
      exact h F hF
  rwa [← div_eq_inv_mul] at this

end MassAux

open MassAux

/-- Theorem 1.2. -/
theorem mass_bound (hs : Setting p lam a) (h : IsRLW p lam a w) (F : Subspace d) :
    mass w ≤ bp p * dim F + cost p a F / lam := by
  obtain ⟨o, ho, hot, hin⟩ := split_rows hs h.pos F
  simp only [h.tau_eq hs] at ho hin
  rw [← sum_t]
  exact mass_of_split (p_pos hs) (dim_nonneg F) h.pos
    (fun i => div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.lam_pos.le) ho hot hin

theorem mass_bound_opt (hs : Setting p lam a) (h : IsRLW p lam a w) (k : ℕ) :
    mass w ≤ bp p * k + opt p a k / lam := by
  exact le_opt_div hs (bp_nonneg p) fun F _ => mass_bound hs h F

theorem mass_bound_scale (hs : Setting p lam a) (h : IsRLW p lam a w) {k : ℕ}
    (hk : opt p a k ≤ lam * k) : mass w ≤ (bp p + 1) * k := by
  have h1 := mass_bound_opt hs h k
  have h2 : opt p a k / lam ≤ k := by
    rw [div_le_iff₀' hs.lam_pos]
    exact hk
  linarith

/-- Always `w i ≤ 1` and `w i ≤ ‖a i‖^p / λ`. -/
theorem weight_le (hs : Setting p lam a) (h : IsRLW p lam a w) (i : Fin n) :
    w i ≤ 1 ∧ w i ≤ ‖a i‖ ^ p / lam := by
  have hA := isRidge_M (p := p) hs.lam_pos a w fun i => (h.pos i).le
  have hp := p_pos hs
  have hq : 0 < q p lam a w i := hA.invQuad_pos (hs.ne_zero i)
  constructor
  · rw [← h.tau_eq hs i]
    obtain ⟨x, hx⟩ : ∃ x, x = app (M p lam a w)⁻¹ (a i) := ⟨_, rfl⟩
    have h1 : quad (M p lam a w) x = q p lam a w i := by rw [hx, q, hA.invQuad_eq]
    have h2 : ⟪a i, x⟫ = q p lam a w i := by rw [hx, q, invQuad_eq_inner hA]
    rw [quad_M] at h1
    have h3 : w i ^ theta p * ⟪a i, x⟫ ^ 2 ≤ ∑ j, w j ^ theta p * ⟪a j, x⟫ ^ 2 :=
      Finset.single_le_sum (f := fun j => w j ^ theta p * ⟪a j, x⟫ ^ 2)
        (fun j _ => mul_nonneg (Real.rpow_nonneg (h.pos j).le _) (sq_nonneg _))
        (Finset.mem_univ i)
    have h4 := mul_nonneg (rho_pos (p := p) hs.lam_pos).le (sq_nonneg ‖x‖)
    rw [h2] at h3
    refine le_of_mul_le_mul_right ?_ hq
    rw [tau]
    linarith
  · rw [h.fixed i, ← sq_div_rho_rpow hp hs.lam_pos (norm_nonneg _)]
    refine Real.rpow_le_rpow hq.le ?_ (by positivity)
    rw [le_div_iff₀' (rho_pos hs.lam_pos)]
    exact hA.invQuad_le _

/-- Lemma 2.4. -/
theorem S_le (hs : Setting p lam a) (hp : 2 ≤ p) (hw : ∀ i, 0 < w i) (F : Subspace d) :
    S p lam a w ≤ dim F + mass w ^ theta p * (cost p a F / lam) ^ (2 / p) := by
  obtain ⟨o, _, hot, hin⟩ := split_rows hs hw F
  rw [Finset.sum_sub_distrib] at hin
  have h1 := (Finset.sum_le_sum fun i _ => hot i).trans
    (holder_sum hp (fun i => (hw i).le)
      fun i => div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.lam_pos.le)
  rw [sum_t] at h1
  unfold S
  linarith

/-- (6). -/
theorem S_cert (hs : Setting p lam a) (hp : 2 ≤ p) (hw : ∀ i, 0 < w i) (k : ℕ) :
    max (S p lam a w - k) 0 ^ (p / 2) * mass w ^ (1 - p / 2) ≤ opt p a k / lam := by
  have hp0 := p_pos hs
  have hhalf : 0 < p / 2 := by positivity
  rcases le_or_gt (S p lam a w - k) 0 with hS | hS
  · rw [max_eq_right hS, Real.zero_rpow hhalf.ne', zero_mul]
    exact div_nonneg (opt_nonneg p a k) hs.lam_pos.le
  rw [max_eq_left hS.le]
  have hW : 0 < mass w := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [S] at hS
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · exact Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have key := le_opt_div (A := 0) (k := k)
    (W := (S p lam a w - k) ^ (p / 2) * mass w ^ (1 - p / 2)) hs le_rfl fun F hF => ?_
  · rwa [zero_mul, zero_add] at key
  rw [zero_mul, zero_add]
  have hT : 0 ≤ cost p a F / lam := div_nonneg (cost_nonneg p a F) hs.lam_pos.le
  have hdim : dim F ≤ k := by unfold dim; exact_mod_cast hF
  have h1 : S p lam a w - k ≤ mass w ^ theta p * (cost p a F / lam) ^ (2 / p) := by
    linarith [S_le hs hp hw F]
  have h2 := Real.rpow_le_rpow hS.le h1 hhalf.le
  rw [Real.mul_rpow (Real.rpow_nonneg hW.le _) (Real.rpow_nonneg hT _),
    ← Real.rpow_mul hW.le, rpow_two_div_half hp0 hT] at h2
  have h3 : mass w ^ (theta p * (p / 2)) * mass w ^ (1 - p / 2) = 1 := by
    rw [← Real.rpow_add hW, show theta p * (p / 2) + (1 - p / 2) = 0 by
      unfold theta; field_simp; ring, Real.rpow_zero]
  calc (S p lam a w - k) ^ (p / 2) * mass w ^ (1 - p / 2)
      ≤ mass w ^ (theta p * (p / 2)) * (cost p a F / lam) * mass w ^ (1 - p / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hW.le _)
    _ = cost p a F / lam := by rw [mul_right_comm, h3, one_mul]

end RidgeLewis
