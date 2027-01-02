import RidgeLewis.Mass
import RidgeLewis.Geom

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

namespace BicAux

variable {n d : ℕ}

/-! ### Scalar facts -/

lemma sq_rpow_half {p t : ℝ} (ht : 0 ≤ t) : (t ^ 2) ^ (p / 2) = t ^ p := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht]
  congr 1
  push_cast
  ring

lemma rpow_inv_half {p w : ℝ} (hp : 0 < p) (hw : 0 ≤ w) : (w ^ (2 / p)) ^ (p / 2) = w := by
  rw [← Real.rpow_mul hw, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]

lemma rpow_le_of_le_add {p t s u : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : t ≤ s + u) : t ^ p ≤ 2 ^ p * (s ^ p + u ^ p) := by
  have h2 : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg (by norm_num) _
  have hs' := Real.rpow_nonneg hs p
  have hu' := Real.rpow_nonneg hu p
  rcases le_total s u with hsu | hsu
  · calc t ^ p ≤ (2 * u) ^ p := Real.rpow_le_rpow ht (by linarith) hp
      _ = 2 ^ p * u ^ p := Real.mul_rpow (by norm_num) hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2
  · calc t ^ p ≤ (2 * s) ^ p := Real.rpow_le_rpow ht (by linarith) hp
      _ = 2 ^ p * s ^ p := Real.mul_rpow (by norm_num) hs
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2

lemma one_le_bp (p : ℝ) : 1 ≤ bp p := le_max_left _ _

lemma half_le_bp (p : ℝ) : p / 2 ≤ bp p := le_max_right _ _

lemma mass_nonneg {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) : 0 ≤ mass w :=
  sum_nonneg fun i _ => (hw i).le

lemma dim_nonneg (F : Subspace d) : 0 ≤ dim F := Nat.cast_nonneg _

/-! ### Spectral description of the head -/

lemma gram_symm (c : Fin n → ℝ) (a : Fin n → Vec d) (x y : Vec d) :
    ⟪x, app (gram c a) y⟫ = ⟪app (gram c a) x, y⟫ := by
  rw [app_gram, app_gram, inner_sum, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm x (a i)]
  ring

/-- Vectors with no component along the eigenvectors below `ρ`. -/
def tailFree (e : Fin d → Vec d) (μ : Fin d → ℝ) (ρ : ℝ) : Subspace d where
  carrier := {x | ∀ j, μ j < ρ → ⟪x, e j⟫ = 0}
  add_mem' := fun hx hy j hj => by rw [inner_add_left, hx j hj, hy j hj, add_zero]
  zero_mem' := fun j _ => inner_zero_left _
  smul_mem' := fun r x hx j hj => by rw [real_inner_smul_left, hx j hj, mul_zero]

lemma head_facts {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (a : Fin n → Vec d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    dim (head (gram c a) ρ) ≤ 2 * ∑ i, c i * invQuad (shift (gram c a) ρ) (a i) ∧
    (∀ b, ‖resid (head (gram c a) ρ) b‖ ^ 2 ≤ 2 * ρ * invQuad (shift (gram c a) ρ) b) ∧
    (∀ x ∈ head (gram c a) ρ, ρ * ‖x‖ ^ 2 ≤ quad (gram c a) x) := by
  obtain ⟨e, μ, hμ, he, -, hinv, htr⟩ := exists_spectral hc a
  have hden : ∀ j, 0 < μ j + ρ := fun j => by linarith [hμ j]
  have hcoord : ∀ x j, ⟪app (gram c a) x, e j⟫ = μ j * ⟪x, e j⟫ := by
    intro x j
    rw [← gram_symm, he, real_inner_smul_right]
  have hmem : ∀ j, ρ ≤ μ j → e j ∈ head (gram c a) ρ := by
    intro j hj
    have hle : Module.End.eigenspace (Matrix.toEuclideanLin (gram c a)) (μ j) ≤
        head (gram c a) ρ :=
      le_iSup₂ (f := fun (ν : ℝ) (_ : ρ ≤ ν) =>
        Module.End.eigenspace (Matrix.toEuclideanLin (gram c a)) ν) (μ j) hj
    exact hle (Module.End.mem_eigenspace_iff.2 (he j))
  have hfree : head (gram c a) ρ ≤ tailFree e μ ρ := by
    refine iSup₂_le fun ν hν x hx j hj => ?_
    have hx' : app (gram c a) x = ν • x := Module.End.mem_eigenspace_iff.1 hx
    have := hcoord x j
    rw [hx', real_inner_smul_left] at this
    have hne : ν - μ j ≠ 0 := by intro h0; linarith
    have h0 : (ν - μ j) * ⟪x, e j⟫ = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left hne
  have hfree' : ∀ x ∈ head (gram c a) ρ, ∀ j, μ j < ρ → ⟪x, e j⟫ = 0 := fun x hx => hfree hx
  refine ⟨?_, ?_, ?_⟩
  · -- dimension
    rw [htr ρ hρ]
    let f : {j // ρ ≤ μ j} → Vec d := fun j => e j
    have hspan : head (gram c a) ρ ≤ Submodule.span ℝ (Set.range f) := by
      intro x hx
      rw [← e.sum_repr' x]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : ρ ≤ μ j
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · rw [real_inner_comm, hfree' x hx j (not_le.1 hj), zero_smul]
        exact Submodule.zero_mem _
    have hrank : finrank ℝ (head (gram c a) ρ) ≤ Fintype.card {j // ρ ≤ μ j} :=
      (Submodule.finrank_mono hspan).trans (finrank_range_le_card (R := ℝ) f)
    have hcard : (Fintype.card {j // ρ ≤ μ j} : ℝ) = ∑ j, if ρ ≤ μ j then (1 : ℝ) else 0 := by
      rw [Fintype.card_subtype, sum_boole]
    calc dim (head (gram c a) ρ) ≤ (Fintype.card {j // ρ ≤ μ j} : ℝ) := Nat.cast_le.2 hrank
      _ = ∑ j, if ρ ≤ μ j then (1 : ℝ) else 0 := hcard
      _ ≤ ∑ j, 2 * (μ j / (μ j + ρ)) := by
        refine sum_le_sum fun j _ => ?_
        split_ifs with hj
        · rw [← mul_div_assoc, le_div_iff₀ (hden j)]
          linarith
        · exact mul_nonneg (by norm_num) (div_nonneg (hμ j) (hden j).le)
      _ = _ := (mul_sum _ _ _).symm
  · -- tail
    intro b
    rw [← e.sum_sq_inner_left, hinv ρ hρ, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : ρ ≤ μ j
    · have : ⟪resid (head (gram c a) ρ) b, e j⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (hmem j hj) (resid_mem _ _)
      rw [this]
      have := div_nonneg (sq_nonneg ⟪b, e j⟫) (hden j).le
      simpa using mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ρ) this
    · have h0 : ⟪(head (gram c a) ρ).starProjection b, e j⟫ = 0 :=
        hfree' _ (Submodule.starProjection_apply_mem _ _) j (not_le.1 hj)
      rw [resid, inner_sub_left, h0, sub_zero, ← mul_div_assoc, le_div_iff₀ (hden j)]
      have := sq_nonneg ⟪b, e j⟫
      have hj' := not_le.1 hj
      nlinarith
  · -- frame
    intro x hx
    have hq : quad (gram c a) x = ∑ j, μ j * ⟪x, e j⟫ ^ 2 := by
      rw [quad, ← e.sum_inner_mul_inner x]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (app (gram c a) x) (e j), hcoord]
      ring
    rw [hq, ← e.sum_sq_inner_left, mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : ρ ≤ μ j
    · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
    · rw [hfree' x hx j (not_le.1 hj)]
      simp

lemma head_facts_G {p lam : ℝ} (hlam : 0 < lam) (a : Fin n → Vec d) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) :
    dim (head (G p a w) (rho p lam)) ≤ 2 * S p lam a w ∧
    (∀ i, ‖resid (head (G p a w) (rho p lam)) (a i)‖ ^ 2 ≤ 2 * rho p lam * q p lam a w i) ∧
    (∀ x ∈ head (G p a w) (rho p lam), rho p lam * ‖x‖ ^ 2 ≤ quad (G p a w) x) := by
  obtain ⟨h1, h2, h3⟩ := head_facts (c := fun i => w i ^ theta p)
    (fun i => Real.rpow_nonneg (hw i).le _) a (rho_pos (p := p) hlam)
  exact ⟨h1, fun i => h2 (a i), h3⟩

lemma tail_scalar {p lam β t wi : ℝ} (hp : 0 < p) (hlam : 0 < lam) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hwi : 0 ≤ wi) (h : t ^ 2 ≤ 2 * β * rho p lam * wi ^ (2 / p)) :
    t ^ p ≤ (2 * β) ^ (p / 2) * lam * wi := by
  have hρ := (rho_pos (p := p) hlam).le
  have h2 : 0 ≤ 2 * β := by positivity
  have hw' := Real.rpow_nonneg hwi (2 / p)
  rw [← sq_rpow_half ht]
  refine (Real.rpow_le_rpow (sq_nonneg t) h (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg h2 hρ) hw', Real.mul_rpow h2 hρ, rho_rpow hp hlam,
    rpow_inv_half hp hwi]

/-! ### Residuals -/

lemma resid_add (F : Subspace d) (x y : Vec d) : resid F (x + y) = resid F x + resid F y := by
  simp only [resid, map_add]
  abel

lemma resid_symm (F : Subspace d) (x y : Vec d) : ⟪x, resid F y⟫ = ⟪resid F x, y⟫ := by
  simp only [resid, inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]

lemma resid_split (H F : Subspace d) (x : Vec d) :
    resid F x = resid F (H.starProjection x) + resid F (resid H x) := by
  rw [← resid_add, show H.starProjection x + resid H x = x by rw [resid, add_sub_cancel]]

lemma norm_sq_proj {m : ℕ} (H : Subspace d) (f : OrthonormalBasis (Fin m) ℝ H) (x : Vec d) :
    ‖H.starProjection x‖ ^ 2 = ∑ l, ⟪x, (f l : Vec d)⟫ ^ 2 := by
  have : ‖H.starProjection x‖ = ‖H.orthogonalProjectionOnto x‖ := rfl
  rw [this, ← f.sum_sq_inner_left]
  simp

/-- The columns of `P_H Q_F`. -/
lemma exists_query (H F : Subspace d) :
    ∃ (l : ℕ) (X : Fin l → Vec d),
      (∀ x, ∑ j, ⟪x, X j⟫ ^ 2 = ‖resid F (H.starProjection x)‖ ^ 2) ∧
      ∑ j, ‖X j‖ ^ 2 ≤ dim H := by
  let e := stdOrthonormalBasis ℝ (Vec d)
  let f := stdOrthonormalBasis ℝ H
  refine ⟨_, fun j => H.starProjection (resid F (e j)), fun x => ?_, ?_⟩
  · rw [← e.sum_sq_inner_left]
    refine sum_congr rfl fun j _ => ?_
    simp only
    rw [← Submodule.inner_starProjection_left_eq_right, resid_symm]
  · simp only [norm_sq_proj H f]
    rw [sum_comm]
    calc ∑ m, ∑ j, ⟪resid F (e j), (f m : Vec d)⟫ ^ 2
        = ∑ m, ‖resid F (f m : Vec d)‖ ^ 2 := by
          refine sum_congr rfl fun m _ => ?_
          rw [← e.sum_sq_inner_right]
          refine sum_congr rfl fun j _ => ?_
          rw [← resid_symm]
      _ ≤ ∑ m : Fin (finrank ℝ H), (1 : ℝ) := by
          refine sum_le_sum fun m _ => ?_
          have h1 : ‖(f m : Vec d)‖ = 1 := f.norm_eq_one m
          have h2 := norm_resid_le F (f m : Vec d)
          rw [h1] at h2
          exact pow_le_one₀ (norm_nonneg _) h2
      _ = dim H := by simp [dim]

end BicAux

open BicAux

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

/-- Theorem 3.1. -/
theorem bicriteria (hs : Setting p lam a) {β : ℝ} (hβ : 1 ≤ β) (h : IsOneSided p lam β a w) :
    dim (head (G p a w) (rho p lam)) ≤ 2 * β * mass w ∧
    (∀ i, ‖resid (head (G p a w) (rho p lam)) (a i)‖ ^ p ≤ (2 * β) ^ (p / 2) * lam * w i) ∧
    cost p a (head (G p a w) (rho p lam)) ≤ (2 * β) ^ (p / 2) * lam * mass w := by
  obtain ⟨h1, h2, -⟩ := head_facts_G (p := p) hs.lam_pos a h.pos
  have hp : 0 < p := by linarith [hs.one_le]
  have hρ := rho_pos (p := p) hs.lam_pos
  have htail : ∀ i, ‖resid (head (G p a w) (rho p lam)) (a i)‖ ^ p ≤
      (2 * β) ^ (p / 2) * lam * w i := by
    intro i
    refine tail_scalar hp hs.lam_pos (by linarith) (norm_nonneg _) (h.pos i).le ?_
    have := mul_le_mul_of_nonneg_left (h.q_le i) (by positivity : 0 ≤ 2 * rho p lam)
    linarith [h2 i]
  refine ⟨?_, htail, ?_⟩
  · have hS : S p lam a w ≤ β * mass w := by
      rw [mass, mul_sum]
      exact sum_le_sum fun i _ => h.le i
    linarith
  · rw [mass, mul_sum]
    exact sum_le_sum fun i _ => htail i

set_option linter.unusedVariables false in
/-- Last claim of Theorem 3.1, stated in original coordinates on `H`. -/
theorem bicriteria_frame (hs : Setting p lam a) {β : ℝ} (hβ : 1 ≤ β)
    (h : IsOneSided p lam β a w) {x : Vec d} (hx : x ∈ head (G p a w) (rho p lam)) :
    quad (M p lam a w) x / 2 ≤ quad (G p a w) x ∧ quad (G p a w) x ≤ quad (M p lam a w) x := by
  have h3 := (head_facts_G (p := p) hs.lam_pos a h.pos).2.2 x hx
  have hρ := rho_pos (p := p) hs.lam_pos
  have : 0 ≤ rho p lam * ‖x‖ ^ 2 := by positivity
  rw [M, quad_shift]
  constructor <;> linarith

set_option linter.unusedVariables false in
/-- Theorem 1.3 at `λ = OPT / k`. -/
theorem bicriteria_opt (hs : Setting p lam a) (h : IsRLW p lam a w) {k : ℕ} (hk : 1 ≤ k)
    (hl : lam * k = opt p a k) :
    dim (head (G p a w) (rho p lam)) ≤ (2 * bp p + 2) * k ∧
    cost p a (head (G p a w) (rho p lam)) ≤ 2 ^ (p / 2) * (bp p + 1) * opt p a k := by
  obtain ⟨h1, -, h3⟩ := bicriteria hs le_rfl (h.oneSided hs)
  have hW := mass_bound_scale hs h hl.ge
  rw [mul_one] at h3
  refine ⟨by linarith, h3.trans ?_⟩
  rw [← hl]
  have : 0 ≤ (2 : ℝ) ^ (p / 2) * lam :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hs.lam_pos.le
  calc (2 : ℝ) ^ (p / 2) * lam * mass w ≤ 2 ^ (p / 2) * lam * ((bp p + 1) * k) :=
        mul_le_mul_of_nonneg_left hW this
    _ = _ := by ring

/-- Corollary 1.4. -/
theorem mass_equiv (hs : Setting p lam a) (h : IsRLW p lam a w) :
    (∀ F : Subspace d, mass w ≤ bp p * (dim F + cost p a F / lam)) ∧
    ∃ F : Subspace d, (dim F + cost p a F / lam) / (2 + 2 ^ (p / 2)) ≤ mass w := by
  have hlam := hs.lam_pos
  refine ⟨fun F => ?_, head (G p a w) (rho p lam), ?_⟩
  · have h1 := mass_bound hs h F
    have h2 : 0 ≤ cost p a F / lam := div_nonneg (cost_nonneg _ _ _) hlam.le
    have := mul_le_mul_of_nonneg_right (one_le_bp p) h2
    linarith
  · obtain ⟨h1, -, h3⟩ := bicriteria hs le_rfl (h.oneSided hs)
    rw [mul_one] at h3
    have h4 : cost p a (head (G p a w) (rho p lam)) / lam ≤ 2 ^ (p / 2) * mass w := by
      rw [div_le_iff₀ hlam]
      linarith
    have : (0 : ℝ) < 2 + 2 ^ (p / 2) := by positivity
    rw [div_le_iff₀ this]
    linarith

namespace BicAux

/-- The constant in the unified form of Lemma 2.7. -/
noncomputable def geomConst (p β : ℝ) : ℝ := 2 * β ^ (1 - p / 2) + 2 + 2 ^ (p / 2 - 1)

lemma geomConst_pos {p β : ℝ} (hβ : 0 < β) : 0 < geomConst p β := by
  unfold geomConst; positivity

lemma geom_unified {p β W K Φ Y N : ℝ} (hβ : 0 < β) (hW : 0 ≤ W) (hK : 1 ≤ K) (hWK : W ≤ K)
    (hΦ : 0 ≤ Φ) (hY : 0 ≤ Y)
    (h1 : p ≤ 2 → N ≤ 2 * β ^ (1 - p / 2) * Φ + 2 * Y)
    (h2 : 2 ≤ p → N ≤ 2 ^ (p / 2 - 1) * (W ^ (p / 2 - 1) * Φ + Y)) :
    N ≤ geomConst p β * (K ^ (bp p - 1) * Φ + Y) := by
  have c1 : 0 ≤ 2 * β ^ (1 - p / 2) := by positivity
  have c2 : (0 : ℝ) ≤ 2 ^ (p / 2 - 1) := by positivity
  rcases le_total p 2 with hp | hp
  · have hb : bp p = 1 := max_eq_left (by linarith)
    rw [hb, sub_self, Real.rpow_zero, one_mul]
    refine (h1 hp).trans ?_
    unfold geomConst
    nlinarith [mul_nonneg c1 hY, mul_nonneg c2 hΦ, mul_nonneg c2 hY]
  · have hb : bp p = p / 2 := max_eq_right (by linarith)
    rw [hb]
    have hA : W ^ (p / 2 - 1) ≤ K ^ (p / 2 - 1) := Real.rpow_le_rpow hW hWK (by linarith)
    have hZ : 0 ≤ K ^ (p / 2 - 1) * Φ + Y := by
      have := Real.rpow_nonneg (by linarith : 0 ≤ K) (p / 2 - 1)
      positivity
    refine (h2 hp).trans ?_
    calc (2 : ℝ) ^ (p / 2 - 1) * (W ^ (p / 2 - 1) * Φ + Y)
        ≤ 2 ^ (p / 2 - 1) * (K ^ (p / 2 - 1) * Φ + Y) :=
          mul_le_mul_of_nonneg_left (by gcongr) c2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold geomConst; linarith) hZ

/-- Purely algebraic assembly of the sensitivity bound. -/
lemma sens_algebra {T B R D A K lam cf Φ Y N t y b wi : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hR : 0 ≤ R) (hD : 0 ≤ D) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hlam : 0 ≤ lam) (hcf : 0 ≤ cf) (hwi : 0 ≤ wi)
    (hΦ : Φ ≤ T * (cf + B * lam * K)) (hY : Y ≤ B * (A * (lam * K)))
    (hN : N ≤ D * (A * Φ + Y)) (hy : y ≤ R * wi * N) (hb : b ≤ B * lam * wi)
    (ht : t ≤ T * (y + b)) :
    t ≤ T * (R * (D * (T * (1 + B) + B)) + B) * wi * (A * cf + A * (lam * K)) := by
  set U := A * cf with hU
  set V := A * (lam * K) with hV
  have hA0 : 0 ≤ A := by linarith
  have hlK : 0 ≤ lam * K := mul_nonneg hlam (by linarith)
  have hU0 : 0 ≤ U := mul_nonneg hA0 hcf
  have hV0 : 0 ≤ V := mul_nonneg hA0 hlK
  have h1 : A * Φ ≤ T * (1 + B) * (U + V) := by
    calc A * Φ ≤ A * (T * (cf + B * lam * K)) := mul_le_mul_of_nonneg_left hΦ hA0
      _ = T * (U + B * V) := by rw [hU, hV]; ring
      _ ≤ T * ((1 + B) * (U + V)) := by
          refine mul_le_mul_of_nonneg_left ?_ hT
          nlinarith [mul_nonneg hB hU0]
      _ = _ := by ring
  have h2 : Y ≤ B * (U + V) := hY.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  have h3 : N ≤ D * (T * (1 + B) + B) * (U + V) := by
    calc N ≤ D * (A * Φ + Y) := hN
      _ ≤ D * (T * (1 + B) * (U + V) + B * (U + V)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD
      _ = _ := by ring
  have h4 : lam ≤ U + V := by
    have : lam ≤ lam * K := le_mul_of_one_le_right hlam hK
    have : lam * K ≤ V := le_mul_of_one_le_left hlK hA
    linarith
  have h5 : y ≤ R * wi * (D * (T * (1 + B) + B) * (U + V)) :=
    hy.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hR hwi))
  have h6 : b ≤ B * (U + V) * wi :=
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hB) hwi)
  calc t ≤ T * (y + b) := ht
    _ ≤ T * (R * wi * (D * (T * (1 + B) + B) * (U + V)) + B * (U + V) * wi) :=
        mul_le_mul_of_nonneg_left (add_le_add h5 h6) hT
    _ = _ := by ring

lemma rpow_eq_mul_rpow_sub_one {K b : ℝ} (hK : 0 < K) : K ^ b = K ^ (b - 1) * K := by
  conv_lhs => rw [show b = b - 1 + 1 by ring]
  rw [Real.rpow_add hK, Real.rpow_one]

lemma opt_algebra {C L s K k lam cf t wi : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (hK : 0 < K) (hk : 0 < k) (hKL : K ≤ L * k) (hlam : 0 ≤ lam) (hcf : lam * k ≤ cf)
    (hwi : 0 ≤ wi)
    (ht : t ≤ C * wi * (K ^ s * cf + lam * (K ^ s * K))) :
    t ≤ C * ((1 + L) * L ^ s) * k ^ s * wi * cf := by
  have hcf0 : 0 ≤ cf := le_trans (by positivity) hcf
  have hL0 : 0 ≤ L := by linarith
  have hA : K ^ s ≤ L ^ s * k ^ s := by
    rw [← Real.mul_rpow hL0 hk.le]
    exact Real.rpow_le_rpow hK.le hKL hs
  have hlK : lam * K ≤ L * cf := by
    calc lam * K ≤ lam * (L * k) := mul_le_mul_of_nonneg_left hKL hlam
      _ = L * (lam * k) := by ring
      _ ≤ L * cf := mul_le_mul_of_nonneg_left hcf hL0
  have hsum : cf + lam * K ≤ (1 + L) * cf := by linarith
  have hsum0 : 0 ≤ cf + lam * K := by positivity
  calc t ≤ C * wi * (K ^ s * cf + lam * (K ^ s * K)) := ht
    _ = C * wi * (K ^ s * (cf + lam * K)) := by ring
    _ ≤ C * wi * (L ^ s * k ^ s * ((1 + L) * cf)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hwi)
        exact mul_le_mul hA hsum hsum0 (le_trans (Real.rpow_nonneg hK.le _) hA)
    _ = _ := by ring

end BicAux

/-- Proposition 3.3. -/
theorem sensitivity (p β : ℝ) (hp : 1 ≤ p) (hβ : 1 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} {lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      Setting p lam a → IsOneSided p lam β a w → ∀ (F : Subspace d) (i : Fin n),
      ‖resid F (a i)‖ ^ p ≤
        C * w i * (max (mass w) 1 ^ (bp p - 1) * cost p a F + lam * max (mass w) 1 ^ bp p) := by
  have hp0 : 0 ≤ p := by linarith
  have hβ0 : 0 < β := by linarith
  have hT : (0 : ℝ) < 2 ^ p := by positivity
  have hB : 0 ≤ (2 * β) ^ (p / 2) := by positivity
  have hR : 0 ≤ β ^ (p / 2) := by positivity
  have hD := geomConst_pos (p := p) hβ0
  refine ⟨2 ^ p * (β ^ (p / 2) * (geomConst p β * (2 ^ p * (1 + (2 * β) ^ (p / 2)) +
    (2 * β) ^ (p / 2))) + (2 * β) ^ (p / 2)), by positivity, ?_⟩
  intro n d lam a w hs h F i
  have hlam := hs.lam_pos
  obtain ⟨hdim, htail, hcost⟩ := bicriteria hs hβ h
  set H := head (G p a w) (rho p lam) with hH
  obtain ⟨l, X, hX, hXf⟩ := exists_query H F
  obtain ⟨g1, g2, g3⟩ := geom_matrix hs hβ h X
  simp only [hX, sq_rpow_half (norm_nonneg _)] at g1 g2 g3
  have hW0 := mass_nonneg h.pos
  have hK1 : 1 ≤ max (mass w) 1 := le_max_right _ _
  have hWK : mass w ≤ max (mass w) 1 := le_max_left _ _
  set K := max (mass w) 1 with hKdef
  have hK0 : 0 < K := by linarith
  have hA1 : 1 ≤ K ^ (bp p - 1) := Real.one_le_rpow hK1 (by linarith [one_le_bp p])
  have hKb : K ^ bp p = K ^ (bp p - 1) * K := rpow_eq_mul_rpow_sub_one hK0
  -- splitting the residual
  have hsplit1 : ∀ j, ‖resid F (a j)‖ ^ p ≤
      2 ^ p * (‖resid F (H.starProjection (a j))‖ ^ p + ‖resid H (a j)‖ ^ p) := by
    intro j
    refine rpow_le_of_le_add hp0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_
    rw [resid_split H F (a j)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_resid_le _ _))
  have hsplit2 : ∀ j, ‖resid F (H.starProjection (a j))‖ ^ p ≤
      2 ^ p * (‖resid F (a j)‖ ^ p + ‖resid H (a j)‖ ^ p) := by
    intro j
    refine rpow_le_of_le_add hp0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_
    have : resid F (H.starProjection (a j)) = resid F (a j) - resid F (resid H (a j)) := by
      rw [resid_split H F (a j), add_sub_cancel_right]
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_resid_le _ _))
  have hΦ0 : 0 ≤ ∑ j, ‖resid F (H.starProjection (a j))‖ ^ p :=
    sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  have hΦ : ∑ j, ‖resid F (H.starProjection (a j))‖ ^ p ≤
      2 ^ p * (cost p a F + (2 * β) ^ (p / 2) * lam * K) := by
    calc ∑ j, ‖resid F (H.starProjection (a j))‖ ^ p
        ≤ ∑ j, 2 ^ p * (‖resid F (a j)‖ ^ p + ‖resid H (a j)‖ ^ p) :=
          sum_le_sum fun j _ => hsplit2 j
      _ = 2 ^ p * (cost p a F + cost p a H) := by rw [← mul_sum, sum_add_distrib]; rfl
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcost.trans ?_)) hT.le
          exact mul_le_mul_of_nonneg_left hWK (mul_nonneg hB hlam.le)
  have hXf0 : 0 ≤ ∑ j, ‖X j‖ ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hY0 : 0 ≤ lam * (∑ j, ‖X j‖ ^ 2) ^ (p / 2) :=
    mul_nonneg hlam.le (Real.rpow_nonneg hXf0 _)
  have hY : lam * (∑ j, ‖X j‖ ^ 2) ^ (p / 2) ≤
      (2 * β) ^ (p / 2) * (K ^ (bp p - 1) * (lam * K)) := by
    have h1 : ∑ j, ‖X j‖ ^ 2 ≤ 2 * β * K :=
      (hXf.trans hdim).trans (mul_le_mul_of_nonneg_left hWK (by positivity))
    have h2 : (∑ j, ‖X j‖ ^ 2) ^ (p / 2) ≤ (2 * β) ^ (p / 2) * K ^ bp p := by
      calc _ ≤ (2 * β * K) ^ (p / 2) := Real.rpow_le_rpow hXf0 h1 (by positivity)
        _ = (2 * β) ^ (p / 2) * K ^ (p / 2) := Real.mul_rpow (by positivity) hK0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hK1 (half_le_bp p)) hB
    calc _ ≤ lam * ((2 * β) ^ (p / 2) * K ^ bp p) := mul_le_mul_of_nonneg_left h2 hlam.le
      _ = _ := by rw [hKb]; ring
  have hN := geom_unified hβ0 hW0 hK1 hWK hΦ0 hY0
    (fun hp2 => (g2 hp2).trans_eq (by ring)) (g3)
  have := sens_algebra hT.le hB hR hD.le hA1 hK1 hlam.le (cost_nonneg p a F) (h.pos i).le
    hΦ hY hN (g1 i) (htail i) (hsplit1 i)
  rw [hKb]
  refine this.trans_eq ?_
  ring

/-- Proposition 3.3, second claim. -/
theorem sensitivity_opt (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      Setting p lam a → IsRLW p lam a w → 1 ≤ k → lam * k = opt p a k →
      ∀ (F : Subspace d), finrank ℝ F ≤ k → ∀ i : Fin n,
      ‖resid F (a i)‖ ^ p ≤ C * (k : ℝ) ^ (bp p - 1) * w i * cost p a F := by
  obtain ⟨C, hC, hsens⟩ := sensitivity p 1 hp le_rfl
  have hb := one_le_bp p
  have hL : 1 ≤ bp p + 1 := by linarith
  have hLs : 0 < (bp p + 1) ^ (bp p - 1) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨C * ((1 + (bp p + 1)) * (bp p + 1) ^ (bp p - 1)), by positivity, ?_⟩
  intro n d k lam a w hs h hk hl F hF i
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK1 : 1 ≤ max (mass w) 1 := le_max_right _ _
  have hKL : max (mass w) 1 ≤ (bp p + 1) * k :=
    max_le (mass_bound_scale hs h hl.ge) (by nlinarith)
  have := hsens hs (h.oneSided hs) F i
  rw [rpow_eq_mul_rpow_sub_one (b := bp p) (by linarith : 0 < max (mass w) 1)] at this
  exact opt_algebra hC.le hL (by linarith) (by linarith) (by linarith) hKL hs.lam_pos.le
    (hl ▸ opt_le p a hF) (h.pos i).le this

end RidgeLewis
