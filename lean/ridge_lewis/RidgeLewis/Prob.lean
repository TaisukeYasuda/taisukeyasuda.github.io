import RidgeLewis.Defs

/-! # Probabilistic tools for the `p = 1` coreset -/

namespace RidgeLewis

open Real Finset Module MeasureTheory
open scoped RealInnerProductSpace

variable {n d : ℕ}

/-- Expectation under independent sampling. -/
def bexp (pr : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ := ∑ s, bernProb pr s * f s

/-- Expectation over uniform random signs. -/
noncomputable def sexp (f : (Fin n → ℝ) → ℝ) : ℝ :=
  bexp (fun _ => 1 / 2) fun s => f fun i => if s i then 1 else -1

/-- Maximum of `|f t|` over a nonempty finite index type. -/
noncomputable def supAbs {T : Type} [Fintype T] [Nonempty T] (f : T → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun t => |f t|

def IsProb (pr : Fin n → ℝ) : Prop := ∀ i, 0 < pr i ∧ pr i ≤ 1

/-- A rotation-invariant averaging of directions that computes Euclidean norms. -/
structure Averaging (d : ℕ) where
  μ : Measure (Vec d)
  prob : IsProbabilityMeasure μ
  c : ℝ
  c_pos : 0 < c
  integrable : Integrable (fun g : Vec d => ‖g‖ ^ 2) μ
  norm_eq : ∀ z : Vec d, ∫ g, |⟪z, g⟫| ∂μ = c * ‖z‖
  second : ∀ z : Vec d, ∫ g, ⟪z, g⟫ ^ 2 ∂μ ≤ 4 * c ^ 2 * ‖z‖ ^ 2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProbAux

/-! ### Basic API for `bexp` -/

/-- One-coordinate expectation. -/
def cm (p : ℝ) (f : Bool → ℝ) : ℝ := p * f true + (1 - p) * f false

/-- Sign attached to a bit. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- Inverse-probability weight attached to a bit. -/
noncomputable def gw (p : ℝ) (b : Bool) : ℝ := if b then p⁻¹ else 0

/-- Uniform expectation over bit vectors. -/
noncomputable def uexp (f : (Fin n → Bool) → ℝ) : ℝ := bexp (fun _ => 1 / 2) f

theorem sexp_eq (f : (Fin n → ℝ) → ℝ) : sexp f = uexp fun r => f fun i => sg (r i) := rfl

theorem bernProb_nonneg {pr : Fin n → ℝ} (hpr : IsProb pr) (s : Fin n → Bool) :
    0 ≤ bernProb pr s := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hpr i).1.le
  · linarith [(hpr i).2]

theorem isProb_half : IsProb (fun _ : Fin n => (1 / 2 : ℝ)) := fun _ => by norm_num

theorem bexp_congr (pr : Fin n → ℝ) {f g : (Fin n → Bool) → ℝ} (h : ∀ s, f s = g s) :
    bexp pr f = bexp pr g := by
  rw [funext h]

theorem bexp_prod (pr : Fin n → ℝ) (f : Fin n → Bool → ℝ) :
    bexp pr (fun s => ∏ i, f i (s i)) = ∏ i, cm (pr i) (f i) := by
  have h1 : bexp pr (fun s => ∏ i, f i (s i)) =
      ∑ s : Fin n → Bool, ∏ i, (if s i then pr i else 1 - pr i) * f i (s i) := by
    unfold bexp bernProb
    simp only [Finset.prod_mul_distrib]
  rw [h1, ← Fintype.prod_sum (fun i b => (if b then pr i else 1 - pr i) * f i b)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [cm]

theorem bexp_const (pr : Fin n → ℝ) (c : ℝ) : bexp pr (fun _ => c) = c := by
  have h := bexp_prod pr (fun _ _ => 1)
  have h1 : ∀ i, cm (pr i) (fun _ => 1) = 1 := fun i => by simp [cm]
  simp only [h1, Finset.prod_const_one] at h
  have h2 : bexp pr (fun _ => c) = c * bexp pr (fun _ => 1) := by
    unfold bexp
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h2, h, mul_one]

theorem bexp_add (pr : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    bexp pr (fun s => f s + g s) = bexp pr f + bexp pr g := by
  unfold bexp
  simp only [mul_add, Finset.sum_add_distrib]

theorem bexp_sub (pr : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    bexp pr (fun s => f s - g s) = bexp pr f - bexp pr g := by
  unfold bexp
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem bexp_mul_left (pr : Fin n → ℝ) (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    bexp pr (fun s => c * f s) = c * bexp pr f := by
  unfold bexp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem bexp_mul_right (pr : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    bexp pr (fun s => f s * c) = bexp pr f * c := by
  unfold bexp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem bexp_sum {ι : Type*} (pr : Fin n → ℝ) (S : Finset ι) (f : ι → (Fin n → Bool) → ℝ) :
    bexp pr (fun s => ∑ k ∈ S, f k s) = ∑ k ∈ S, bexp pr (f k) := by
  unfold bexp
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem bexp_comm {m : ℕ} (pr : Fin n → ℝ) (pr' : Fin m → ℝ)
    (f : (Fin n → Bool) → (Fin m → Bool) → ℝ) :
    bexp pr (fun s => bexp pr' (f s)) = bexp pr' (fun r => bexp pr fun s => f s r) := by
  unfold bexp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

theorem bexp_mono {pr : Fin n → ℝ} (hpr : IsProb pr) {f g : (Fin n → Bool) → ℝ}
    (h : ∀ s, f s ≤ g s) : bexp pr f ≤ bexp pr g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (bernProb_nonneg hpr s)

theorem bexp_nonneg {pr : Fin n → ℝ} (hpr : IsProb pr) {f : (Fin n → Bool) → ℝ}
    (h : ∀ s, 0 ≤ f s) : 0 ≤ bexp pr f :=
  Finset.sum_nonneg fun s _ => mul_nonneg (bernProb_nonneg hpr s) (h s)

theorem uexp_mono {f g : (Fin n → Bool) → ℝ} (h : ∀ s, f s ≤ g s) : uexp f ≤ uexp g :=
  bexp_mono isProb_half h

/-- Expectation of a function of one coordinate. -/
theorem bexp_coord (pr : Fin n → ℝ) (i : Fin n) (f : Bool → ℝ) :
    bexp pr (fun s => f (s i)) = cm (pr i) f := by
  have h := bexp_prod pr (fun j b => if j = i then f b else 1)
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, cm]
  · simp

theorem cm_gw {p : ℝ} (hp : 0 < p) : cm p (gw p) = 1 := by
  simp [cm, gw, hp.ne']

theorem bexp_gw {pr : Fin n → ℝ} (hpr : IsProb pr) (i : Fin n) :
    bexp pr (fun s => gw (pr i) (s i)) = 1 := by
  rw [bexp_coord, cm_gw (hpr i).1]

/-- Jensen for squares. -/
theorem sq_bexp_le {pr : Fin n → ℝ} (hpr : IsProb pr) (f : (Fin n → Bool) → ℝ) :
    bexp pr f ^ 2 ≤ bexp pr (fun s => f s ^ 2) := by
  set m := bexp pr f with hm
  have h := bexp_nonneg hpr (f := fun s => (f s - m) ^ 2) fun s => sq_nonneg _
  have h2 : bexp pr (fun s => (f s - m) ^ 2) =
      bexp pr (fun s => f s ^ 2 - (2 * m) * f s + m ^ 2) :=
    bexp_congr pr fun s => by ring
  rw [h2, bexp_add, bexp_sub, bexp_mul_left, bexp_const, ← hm] at h
  nlinarith

/-! ### Joint expectation over sampling and signs -/

noncomputable def jexp (pr : Fin n → ℝ) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  bexp pr fun s => uexp (F s)

noncomputable def jm (p : ℝ) (f : Bool → Bool → ℝ) : ℝ := cm p fun b => cm (1 / 2) (f b)

theorem jexp_prod (pr : Fin n → ℝ) (f : Fin n → Bool → Bool → ℝ) :
    jexp pr (fun s r => ∏ i, f i (s i) (r i)) = ∏ i, jm (pr i) (f i) := by
  unfold jexp uexp jm
  rw [← bexp_prod pr (fun i b => cm (1 / 2) (f i b))]
  exact bexp_congr pr fun s => bexp_prod _ (fun i => f i (s i))

theorem jexp_congr (pr : Fin n → ℝ) {F G : (Fin n → Bool) → (Fin n → Bool) → ℝ}
    (h : ∀ s r, F s r = G s r) : jexp pr F = jexp pr G :=
  bexp_congr pr fun s => bexp_congr _ (h s)

theorem jexp_mono {pr : Fin n → ℝ} (hpr : IsProb pr)
    {F G : (Fin n → Bool) → (Fin n → Bool) → ℝ} (h : ∀ s r, F s r ≤ G s r) :
    jexp pr F ≤ jexp pr G :=
  bexp_mono hpr fun s => uexp_mono (h s)

theorem jexp_sum {ι : Type*} (pr : Fin n → ℝ) (S : Finset ι)
    (F : ι → (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    jexp pr (fun s r => ∑ k ∈ S, F k s r) = ∑ k ∈ S, jexp pr (F k) := by
  unfold jexp uexp
  simp only [bexp_sum]

theorem jexp_add (pr : Fin n → ℝ) (F G : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    jexp pr (fun s r => F s r + G s r) = jexp pr F + jexp pr G := by
  unfold jexp uexp
  simp only [bexp_add]

theorem jexp_const (pr : Fin n → ℝ) (c : ℝ) : jexp pr (fun _ _ => c) = c := by
  unfold jexp uexp
  simp only [bexp_const]

theorem jexp_mul_left (pr : Fin n → ℝ) (c : ℝ) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    jexp pr (fun s r => c * F s r) = c * jexp pr F := by
  unfold jexp uexp
  simp only [bexp_mul_left]

theorem jexp_mul_right (pr : Fin n → ℝ) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) (c : ℝ) :
    jexp pr (fun s r => F s r * c) = jexp pr F * c := by
  unfold jexp uexp
  simp only [bexp_mul_right]

/-- Signed weight. -/
noncomputable def sw8 (p : ℝ) (b c : Bool) : ℝ := sg c * gw p b

theorem jm_one (p : ℝ) : jm p (fun _ _ => 1) = 1 := by
  simp [jm, cm]

theorem jexp_pair {pr : Fin n → ℝ} (hpr : IsProb pr) (i j : Fin n) :
    jexp pr (fun s r => sw8 (pr i) (s i) (r i) * sw8 (pr j) (s j) (r j)) =
      if i = j then (pr i)⁻¹ else 0 := by
  let f : Fin n → Bool → Bool → ℝ := fun k b c =>
    (if k = i then sw8 (pr k) b c else 1) * (if k = j then sw8 (pr k) b c else 1)
  have h : jexp pr (fun s r => sw8 (pr i) (s i) (r i) * sw8 (pr j) (s j) (r j)) =
      ∏ k, jm (pr k) (f k) := by
    rw [← jexp_prod]
    refine jexp_congr pr fun s r => ?_
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hp := (hpr i).1.ne'
  rw [h]
  split_ifs with hij
  · subst hij
    rw [Finset.prod_eq_single i]
    · simp [f, jm, cm, sw8, sg, gw]
      field_simp
      ring
    · intro k _ hk
      simp [f, hk, jm_one]
    · simp
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [f, hij, jm, cm, sw8, sg, gw]
    ring_nf
    simp

theorem quad_sum (A : Mat d) (w : Fin n → ℝ) (u : Fin n → Vec d) :
    quad A (∑ i, w i • u i) = ∑ i, ∑ j, w i * w j * ⟪u i, app A (u j)⟫ := by
  unfold quad app
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem jexp_quad {pr : Fin n → ℝ} (hpr : IsProb pr) (u : Fin n → Vec d) (A : Mat d) :
    jexp pr (fun s r => quad A (∑ i, sw8 (pr i) (s i) (r i) • u i)) =
      ∑ i, quad A (u i) / pr i := by
  simp only [quad_sum, jexp_sum, jexp_mul_right, jexp_pair hpr]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [quad, div_eq_inv_mul]

/-! ### Sup API -/

section Sup
variable {T : Type} [Fintype T] [Nonempty T]

theorem le_supAbs (f : T → ℝ) (t : T) : |f t| ≤ supAbs f :=
  Finset.le_sup' (fun t => |f t|) (Finset.mem_univ t)

theorem supAbs_le {f : T → ℝ} {a : ℝ} (h : ∀ t, |f t| ≤ a) : supAbs f ≤ a :=
  Finset.sup'_le _ _ fun t _ => h t

theorem exists_supAbs (f : T → ℝ) : ∃ t, supAbs f = |f t| := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T)) fun t => |f t|
  exact ⟨t, ht⟩

theorem supAbs_nonneg (f : T → ℝ) : 0 ≤ supAbs f :=
  (abs_nonneg _).trans (le_supAbs f (Classical.arbitrary T))

theorem sq_le_supAbs_sq (f : T → ℝ) (t : T) : f t ^ 2 ≤ supAbs f ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_supAbs f t) 2

noncomputable def sup1 (f : T → ℝ) : ℝ := univ.sup' univ_nonempty f

theorem le_sup1 (f : T → ℝ) (t : T) : f t ≤ sup1 f :=
  Finset.le_sup' f (Finset.mem_univ t)

theorem sup1_le {f : T → ℝ} {a : ℝ} (h : ∀ t, f t ≤ a) : sup1 f ≤ a :=
  Finset.sup'_le _ _ fun t _ => h t

theorem exists_sup1 (f : T → ℝ) : ∃ t, sup1 f = f t := by
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T)) f
  exact ⟨t, ht⟩

/-! ### Symmetrization -/

/-- Squared supremum of a weighted sum. -/
noncomputable def ms (a : T → Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  supAbs (fun t => ∑ i, w i * a t i) ^ 2

theorem ms_nonneg (a : T → Fin n → ℝ) (w : Fin n → ℝ) : 0 ≤ ms a w := sq_nonneg _

theorem ms_jensen {pr : Fin n → ℝ} (hpr : IsProb pr) (a : T → Fin n → ℝ) (s : Fin n → Bool) :
    ms a (fun i => gw (pr i) (s i) - 1) ≤
      bexp pr fun s' => ms a fun i => gw (pr i) (s i) - gw (pr i) (s' i) := by
  obtain ⟨t, ht⟩ := exists_supAbs fun t => ∑ i, (gw (pr i) (s i) - 1) * a t i
  have hmean : bexp pr (fun s' => ∑ i, (gw (pr i) (s i) - gw (pr i) (s' i)) * a t i) =
      ∑ i, (gw (pr i) (s i) - 1) * a t i := by
    rw [bexp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bexp_mul_right, bexp_sub, bexp_const, bexp_gw hpr]
  unfold ms
  rw [ht, sq_abs, ← hmean]
  exact (sq_bexp_le hpr _).trans
    (bexp_mono hpr fun s' => sq_le_supAbs_sq
      (fun t => ∑ i, (gw (pr i) (s i) - gw (pr i) (s' i)) * a t i) t)

theorem ms_sub_le (a : T → Fin n → ℝ) (σ w w' : Fin n → ℝ) :
    ms a (fun i => σ i * (w i - w' i)) ≤
      2 * ms a (fun i => σ i * w i) + 2 * ms a (fun i => σ i * w' i) := by
  obtain ⟨t, ht⟩ := exists_supAbs fun t => ∑ i, σ i * (w i - w' i) * a t i
  have h1 := sq_le_supAbs_sq (fun t => ∑ i, σ i * w i * a t i) t
  have h2 := sq_le_supAbs_sq (fun t => ∑ i, σ i * w' i * a t i) t
  have h3 : ∑ i, σ i * (w i - w' i) * a t i =
      (∑ i, σ i * w i * a t i) - ∑ i, σ i * w' i * a t i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold ms
  rw [ht, sq_abs, h3]
  nlinarith [sq_nonneg ((∑ i, σ i * w i * a t i) + ∑ i, σ i * w' i * a t i)]

end Sup

/-- Reindexing a sum along an involution. -/
theorem sum_invol {α : Type*} [Fintype α] (e : α → α) (he : Function.Involutive e)
    (f : α → ℝ) : ∑ x, f (e x) = ∑ x, f x :=
  Equiv.sum_comp he.toPerm f

/-- Swap coordinates where `r i = false`. -/
def sw (r s s' : Fin n → Bool) : Fin n → Bool := fun i => if r i then s i else s' i

theorem sw_left (r s s' : Fin n → Bool) : sw r (sw r s s') (sw r s' s) = s := by
  funext i; unfold sw; cases r i <;> rfl

theorem sw_prob (pr : Fin n → ℝ) (r s s' : Fin n → Bool) :
    bernProb pr (sw r s s') * bernProb pr (sw r s' s) = bernProb pr s * bernProb pr s' := by
  unfold bernProb
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold sw
  cases r i
  · exact mul_comm _ _
  · rfl

theorem dexp_eq (pr : Fin n → ℝ) (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    bexp pr (fun s => bexp pr (F s)) =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), bernProb pr p.1 * bernProb pr p.2 * F p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  unfold bexp
  simp only [Finset.mul_sum, mul_assoc]

theorem dexp_swap (pr : Fin n → ℝ) (r : Fin n → Bool)
    (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    bexp pr (fun s => bexp pr fun s' => F (sw r s s') (sw r s' s)) =
      bexp pr (fun s => bexp pr (F s)) := by
  rw [dexp_eq, dexp_eq]
  have hinv : Function.Involutive
      (fun p : (Fin n → Bool) × (Fin n → Bool) => (sw r p.1 p.2, sw r p.2 p.1)) := by
    intro p
    simp [sw_left]
  rw [← sum_invol _ hinv
    (fun p : (Fin n → Bool) × (Fin n → Bool) => bernProb pr p.1 * bernProb pr p.2 * F p.1 p.2)]
  simp only [sw_prob]

theorem sw_diff (pr : Fin n → ℝ) (r s s' : Fin n → Bool) :
    (fun i => gw (pr i) (sw r s s' i) - gw (pr i) (sw r s' s i)) =
      fun i => sg (r i) * (gw (pr i) (s i) - gw (pr i) (s' i)) := by
  funext i
  unfold sw sg
  cases r i
  · simp
  · simp

/-! ### Flipping signs -/

theorem bernProb_half (r : Fin n → Bool) : bernProb (fun _ => 1 / 2) r = (1 / 2 : ℝ) ^ n := by
  unfold bernProb
  have : ∀ i : Fin n, (if r i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
    intro i; split_ifs <;> norm_num
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem uexp_invol (e : (Fin n → Bool) → (Fin n → Bool)) (he : Function.Involutive e)
    (f : (Fin n → Bool) → ℝ) : uexp (fun r => f (e r)) = uexp f := by
  unfold uexp bexp
  simp only [bernProb_half]
  exact sum_invol e he fun r => (1 / 2 : ℝ) ^ n * f r

def flip (j : Fin n) (r : Fin n → Bool) : Fin n → Bool := Function.update r j (!r j)

theorem flip_invol (j : Fin n) : Function.Involutive (flip j) := by
  intro r
  simp [flip]

theorem uexp_neg (f : (Fin n → Bool) → ℝ) : uexp (fun r => f fun i => !r i) = uexp f :=
  uexp_invol (fun r i => !r i) (fun r => by simp) f

/-- Average over the two values of coordinate `j`. -/
theorem uexp_avg (j : Fin n) (f : (Fin n → Bool) → ℝ) :
    uexp f = uexp fun r =>
      (1 / 2) * (f (Function.update r j true) + f (Function.update r j false)) := by
  have h : (fun r => (1 / 2) * (f (Function.update r j true) + f (Function.update r j false))) =
      fun r => (1 / 2) * (f r + f (flip j r)) := by
    funext r
    unfold flip
    cases hr : r j
    · have : Function.update r j false = r := by rw [← hr]; simp
      rw [this]; simp [add_comm]
    · have : Function.update r j true = r := by rw [← hr]; simp
      rw [this]; simp
  rw [h]
  have h2 := uexp_invol (flip j) (flip_invol j) f
  unfold uexp at h2 ⊢
  rw [bexp_mul_left, bexp_add, h2]
  ring

/-! ### Contraction -/

/-- `(max x 0)²`. -/
def G (x : ℝ) : ℝ := max x 0 ^ 2

theorem G_nonneg (x : ℝ) : 0 ≤ G x := sq_nonneg _

theorem G_mono {x y : ℝ} (h : x ≤ y) : G x ≤ G y :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2

theorem core {u v w P Q : ℝ} (hu : u ≤ P) (hvw : v ≤ w) (h : v ≤ Q ∨ (v ≤ P ∧ w ≤ Q)) :
    G u + G v ≤ G P + G Q := by
  rcases h with h | ⟨hv, hw⟩
  · exact add_le_add (G_mono hu) (G_mono h)
  · rcases le_total u w with h' | h'
    · linarith [G_mono hv, G_mono (h'.trans hw)]
    · exact add_le_add (G_mono hu) (G_mono (hvw.trans hw))

section Contract
variable {T : Type} [Fintype T] [Nonempty T]

theorem step_oriented (x y : T → ℝ) (t1 t2 : T) {P Q : ℝ}
    (hP : ∀ t, x t + y t ≤ P) (hQ : ∀ t, x t - y t ≤ Q) (hy : 0 ≤ y t1) :
    G (x t1 + |y t1|) + G (x t2 - |y t2|) ≤ G P + G Q := by
  rw [abs_of_nonneg hy]
  refine core (w := x t2 + |y t2|) (hP t1) (by linarith [abs_nonneg (y t2)]) ?_
  rcases le_total 0 (y t2) with h | h
  · left; rw [abs_of_nonneg h]; exact hQ t2
  · right; rw [abs_of_nonpos h]
    constructor
    · linarith [hP t2]
    · linarith [hQ t2]

/-- One-coordinate contraction step. -/
theorem step (x y : T → ℝ) :
    G (sup1 fun t => x t + |y t|) + G (sup1 fun t => x t - |y t|) ≤
      G (sup1 fun t => x t + y t) + G (sup1 fun t => x t - y t) := by
  obtain ⟨t1, h1⟩ := exists_sup1 fun t => x t + |y t|
  obtain ⟨t2, h2⟩ := exists_sup1 fun t => x t - |y t|
  rw [h1, h2]
  rcases le_total 0 (y t1) with h | h
  · exact step_oriented x y t1 t2 (le_sup1 fun t => x t + y t)
      (le_sup1 fun t => x t - y t) h
  · have := step_oriented x (fun t => -y t) t1 t2
      (P := sup1 fun t => x t - y t) (Q := sup1 fun t => x t + y t)
      (fun t => by simpa [sub_eq_add_neg] using le_sup1 (fun t => x t - y t) t)
      (fun t => by simpa using le_sup1 (fun t => x t + y t) t) (by linarith)
    simp only [abs_neg] at this
    linarith

/-- Coordinates in `S` keep their sign, the others are replaced by absolute values. -/
def mix (S : Finset (Fin n)) (θ : T → Fin n → ℝ) (t : T) (i : Fin n) : ℝ :=
  if i ∈ S then θ t i else |θ t i|

noncomputable def obj (m : T → Fin n → ℝ) : ℝ :=
  uexp fun r => G (sup1 fun t => ∑ i, sg (r i) * m t i)

def rest (j : Fin n) (m : T → Fin n → ℝ) (r : Fin n → Bool) (t : T) : ℝ :=
  ∑ i ∈ univ.erase j, sg (r i) * m t i

theorem sum_update (j : Fin n) (m : T → Fin n → ℝ) (r : Fin n → Bool) (b : Bool) :
    (fun t => ∑ i, sg (Function.update r j b i) * m t i) =
      fun t => rest j m r t + sg b * m t j := by
  funext t
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem obj_avg (j : Fin n) (m : T → Fin n → ℝ) :
    obj m = uexp fun r => (1 / 2) *
      (G (sup1 fun t => rest j m r t + m t j) + G (sup1 fun t => rest j m r t - m t j)) := by
  unfold obj
  rw [uexp_avg j]
  refine bexp_congr _ fun r => ?_
  simp only [sum_update]
  simp [sg, sub_eq_add_neg]

theorem obj_insert {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) (θ : T → Fin n → ℝ) :
    obj (mix S θ) ≤ obj (mix (insert j S) θ) := by
  rw [obj_avg j, obj_avg j (mix (insert j S) θ)]
  refine uexp_mono fun r => ?_
  have hr : rest j (mix (insert j S) θ) r = rest j (mix S θ) r := by
    funext t
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [mix, Finset.ne_of_mem_erase hi]
  have h1 : ∀ t, mix S θ t j = |θ t j| := fun t => by simp [mix, hj]
  have h2 : ∀ t, mix (insert j S) θ t j = θ t j := fun t => by simp [mix]
  simp only [hr, h1, h2]
  exact mul_le_mul_of_nonneg_left (step _ fun t => θ t j) (by norm_num)

theorem obj_le (S : Finset (Fin n)) (θ : T → Fin n → ℝ) : obj (mix ∅ θ) ≤ obj (mix S θ) := by
  induction S using Finset.induction_on with
  | empty => exact le_rfl
  | insert j S hj ih => exact ih.trans (obj_insert hj θ)

theorem supAbs_sq_le_G (f : T → ℝ) : supAbs f ^ 2 ≤ G (sup1 f) + G (sup1 fun t => -f t) := by
  obtain ⟨t, ht⟩ := exists_supAbs f
  rw [ht]
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ 2 ≤ G y := by
    intro x y hx hxy
    exact pow_le_pow_left₀ hx (le_max_of_le_left hxy) 2
  rcases le_total 0 (f t) with h | h
  · rw [abs_of_nonneg h]
    linarith [key _ _ h (le_sup1 f t), G_nonneg (sup1 fun t => -f t)]
  · rw [abs_of_nonpos h]
    linarith [key _ _ (neg_nonneg.2 h) (le_sup1 (fun t => -f t) t), G_nonneg (sup1 f)]

theorem G_le_supAbs_sq (f : T → ℝ) : G (sup1 f) ≤ supAbs f ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sup1_le fun t => (le_abs_self _).trans (le_supAbs f t)) (supAbs_nonneg f)) 2

theorem sg_not (b : Bool) : sg (!b) = -sg b := by
  cases b <;> simp [sg]

/-- Contraction for absolute values in mean square. -/
theorem contract (θ : T → Fin n → ℝ) :
    uexp (fun r => ms (fun t i => |θ t i|) fun i => sg (r i)) ≤
      2 * uexp (fun r => ms θ fun i => sg (r i)) := by
  set m : T → Fin n → ℝ := fun t i => |θ t i| with hm
  have e0 : mix ∅ θ = m := by funext t i; simp [mix, hm]
  have e1 : mix univ θ = θ := by funext t i; simp [mix]
  have h1 := obj_le univ θ
  rw [e0, e1] at h1
  have h2 : obj θ ≤ uexp (fun r => ms θ fun i => sg (r i)) :=
    uexp_mono fun r => G_le_supAbs_sq _
  have h3 : uexp (fun r => G (sup1 fun t => -∑ i, sg (r i) * m t i)) = obj m := by
    unfold obj
    rw [← uexp_neg]
    refine bexp_congr _ fun r => ?_
    simp [sg_not, Finset.sum_neg_distrib]
  have h4 : uexp (fun r => ms m fun i => sg (r i)) ≤
      obj m + uexp (fun r => G (sup1 fun t => -∑ i, sg (r i) * m t i)) := by
    unfold obj uexp
    rw [← bexp_add]
    exact uexp_mono fun r => supAbs_sq_le_G _
  linarith

theorem symmetrize {pr : Fin n → ℝ} (hpr : IsProb pr) (a : T → Fin n → ℝ) :
    bexp pr (fun s => ms a fun i => gw (pr i) (s i) - 1) ≤
      4 * bexp pr (fun s => uexp fun r => ms a fun i => sg (r i) * gw (pr i) (s i)) := by
  let H : (Fin n → Bool) → ℝ := fun s => uexp fun r => ms a fun i => sg (r i) * gw (pr i) (s i)
  let D : ℝ := bexp pr fun s => bexp pr fun s' =>
    ms a fun i => gw (pr i) (s i) - gw (pr i) (s' i)
  have h1 : bexp pr (fun s => ms a fun i => gw (pr i) (s i) - 1) ≤ D :=
    bexp_mono hpr (ms_jensen hpr a)
  have h2 : D = bexp pr fun s => bexp pr fun s' => uexp fun r =>
      ms a fun i => sg (r i) * (gw (pr i) (s i) - gw (pr i) (s' i)) := by
    have : ∀ r : Fin n → Bool, (bexp pr fun s => bexp pr fun s' =>
        ms a fun i => sg (r i) * (gw (pr i) (s i) - gw (pr i) (s' i))) = D := by
      intro r
      simp only [← sw_diff]
      exact dexp_swap pr r fun s s' => ms a fun i => gw (pr i) (s i) - gw (pr i) (s' i)
    symm
    calc _ = bexp pr fun s => uexp fun r => bexp pr fun s' =>
          ms a fun i => sg (r i) * (gw (pr i) (s i) - gw (pr i) (s' i)) :=
          bexp_congr pr fun s => bexp_comm _ _ _
      _ = uexp fun r => bexp pr fun s => bexp pr fun s' =>
          ms a fun i => sg (r i) * (gw (pr i) (s i) - gw (pr i) (s' i)) := bexp_comm _ _ _
      _ = D := by simp only [this]; exact bexp_const _ _
  have h3 : D ≤ bexp pr fun s => bexp pr fun s' => 2 * H s + 2 * H s' := by
    rw [h2]
    refine bexp_mono hpr fun s => bexp_mono hpr fun s' => ?_
    have := uexp_mono fun r =>
      ms_sub_le a (fun i => sg (r i)) (fun i => gw (pr i) (s i)) (fun i => gw (pr i) (s' i))
    simp only [H]
    unfold uexp at this ⊢
    rwa [bexp_add, bexp_mul_left, bexp_mul_left] at this
  simp only [bexp_add, bexp_mul_left, bexp_const] at h3
  change _ ≤ 4 * bexp pr H
  linarith

theorem symm_contract_aux {pr : Fin n → ℝ} (hpr : IsProb pr) (θ : T → Fin n → ℝ) :
    bexp pr (fun s => ms (fun t i => |θ t i|) fun i => gw (pr i) (s i) - 1) ≤
      64 * bexp pr (fun s => uexp fun r => ms θ fun i => sg (r i) * gw (pr i) (s i)) := by
  refine (symmetrize hpr _).trans ?_
  rw [← bexp_mul_left, ← bexp_mul_left]
  refine bexp_mono hpr fun s => ?_
  have h := contract fun t i => gw (pr i) (s i) * θ t i
  have hgw : ∀ i, 0 ≤ gw (pr i) (s i) := fun i => by
    unfold gw; split_ifs
    · exact inv_nonneg.2 (hpr i).1.le
    · exact le_rfl
  have e1 : (uexp fun r => ms (fun t i => |gw (pr i) (s i) * θ t i|) fun i => sg (r i)) =
      uexp fun r => ms (fun t i => |θ t i|) fun i => sg (r i) * gw (pr i) (s i) := by
    refine bexp_congr _ fun r => ?_
    unfold ms
    congr 2
    funext t
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [abs_mul, abs_of_nonneg (hgw i)]; ring
  have e2 : (uexp fun r => ms (fun t i => gw (pr i) (s i) * θ t i) fun i => sg (r i)) =
      uexp fun r => ms θ fun i => sg (r i) * gw (pr i) (s i) := by
    refine bexp_congr _ fun r => ?_
    unfold ms
    congr 2
    funext t
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at h
  have h0 : 0 ≤ uexp fun r => ms θ fun i => sg (r i) * gw (pr i) (s i) :=
    bexp_nonneg isProb_half fun r => ms_nonneg _ _
  linarith

/-! ### Maximal inequality -/

theorem avg_exp_le {x : ℝ} (hx : |x| ≤ 1) : (exp x + exp (-x)) / 2 ≤ 1 + x ^ 2 := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg]))).2
  linarith

theorem jm_exp_le {p b l : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hx : |l * (p⁻¹ * b)| ≤ 1) :
    jm p (fun c e => exp (l * (sg e * gw p c * b))) ≤ exp (l ^ 2 * (b ^ 2 / p)) := by
  have h := avg_exp_le hx
  have e : jm p (fun c e => exp (l * (sg e * gw p c * b))) =
      p * ((exp (l * (p⁻¹ * b)) + exp (-(l * (p⁻¹ * b)))) / 2) + (1 - p) := by
    have e1 : l * (sg true * gw p true * b) = l * (p⁻¹ * b) := by
      change l * (1 * p⁻¹ * b) = _; ring
    have e2 : l * (sg false * gw p true * b) = -(l * (p⁻¹ * b)) := by
      change l * (-1 * p⁻¹ * b) = _; ring
    have e3 : ∀ e, exp (l * (sg e * gw p false * b)) = 1 := fun e => by
      change exp (l * (sg e * 0 * b)) = 1; simp
    unfold jm cm
    simp only [e1, e2, e3]
    ring
  rw [e]
  have e2 : l ^ 2 * (b ^ 2 / p) = p * (l * (p⁻¹ * b)) ^ 2 := by
    field_simp
  rw [e2]
  have := mul_le_mul_of_nonneg_left h hp.le
  linarith [Real.add_one_le_exp (p * (l * (p⁻¹ * b)) ^ 2)]

theorem jm_exp_nonneg {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (f : Bool → Bool → ℝ) :
    0 ≤ jm p (fun c e => exp (f c e)) := by
  unfold jm cm
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem mgf_le {pr : Fin n → ℝ} (hpr : IsProb pr) (b : Fin n → ℝ) {B V l : ℝ}
    (hl : |l| * B ≤ 1) (hb : ∀ i, |b i| ≤ B * pr i) (hv : ∑ i, b i ^ 2 / pr i ≤ V) :
    jexp pr (fun s r => exp (l * ∑ i, sg (r i) * gw (pr i) (s i) * b i)) ≤ exp (l ^ 2 * V) := by
  rw [jexp_congr pr (G := fun s r => ∏ i, exp (l * (sg (r i) * gw (pr i) (s i) * b i)))
    (fun s r => by rw [Finset.mul_sum, Real.exp_sum])]
  rw [jexp_prod pr fun i c e => exp (l * (sg e * gw (pr i) c * b i))]
  calc _ ≤ ∏ i, exp (l ^ 2 * (b i ^ 2 / pr i)) := by
        refine Finset.prod_le_prod₀ (fun i _ => jm_exp_nonneg (hpr i).1 (hpr i).2 _)
          fun i _ => jm_exp_le (hpr i).1 (hpr i).2 ?_
        have hp := (hpr i).1
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hp)]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)) hl
        rw [inv_mul_le_iff₀ hp, mul_comm]
        exact hb i
    _ = exp (l ^ 2 * ∑ i, b i ^ 2 / pr i) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := by gcongr

theorem sq_le_exp (y K : ℝ) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    y ^ 2 ≤ 2 * K ^ 2 + 4 * exp (-K) * exp y := by
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total y K with h | h
  · nlinarith [Real.exp_pos (-K + y)]
  · have h1 := Real.pow_div_factorial_le_exp (x := -K + y) (by linarith) 2
    norm_num [Nat.factorial] at h1
    nlinarith [sq_nonneg (-K + y - K)]

theorem exp_supAbs_le (f : T → ℝ) (l : ℝ) :
    exp (l * supAbs f) ≤ ∑ t, (exp (l * f t) + exp (-l * f t)) := by
  obtain ⟨t, ht⟩ := exists_supAbs f
  refine le_trans ?_ (Finset.single_le_sum (f := fun t => exp (l * f t) + exp (-l * f t))
    (fun t _ => by positivity) (Finset.mem_univ t))
  rw [ht]
  rcases le_total 0 (f t) with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos (-l * f t)]
  · rw [abs_of_nonpos h, show l * -f t = -l * f t by ring]
    linarith [Real.exp_pos (l * f t)]

theorem max_sq_aux {pr : Fin n → ℝ} (hpr : IsProb pr) (b : T → Fin n → ℝ) {B V L R : ℝ}
    (hL : L = log (2 * Fintype.card T)) (hL0 : 0 ≤ L) (hR : 0 < R) (hRB : B ≤ R)
    (hRV : V ≤ R ^ 2 * L)
    (hb : ∀ t i, |b t i| ≤ B * pr i) (hv : ∀ t, ∑ i, b t i ^ 2 / pr i ≤ V) :
    jexp pr (fun s r => ms b fun i => sg (r i) * gw (pr i) (s i)) ≤
      R ^ 2 * (8 * L ^ 2 + 4) := by
  let X : (Fin n → Bool) → (Fin n → Bool) → T → ℝ :=
    fun s r t => ∑ i, sg (r i) * gw (pr i) (s i) * b t i
  set l := R⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 hR
  have hlB : |l| * B ≤ 1 := by
    rw [abs_of_pos hl0, hl, inv_mul_le_iff₀ hR, mul_one]; exact hRB
  have hlB' : |-l| * B ≤ 1 := by rwa [abs_neg]
  have hlV : l ^ 2 * V ≤ L := by
    rw [hl, inv_pow, inv_mul_le_iff₀ (by positivity)]; exact hRV
  have hN : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  -- exponential moment of the max
  have hE : jexp pr (fun s r => exp (l * supAbs (X s r))) ≤ exp (L + L) := by
    refine (jexp_mono hpr fun s r => exp_supAbs_le (X s r) l).trans ?_
    rw [jexp_sum]
    calc _ ≤ ∑ _t : T, 2 * exp L := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [jexp_add]
          have h1 := mgf_le hpr (b t) hlB (hb t) (hv t)
          have h2 := mgf_le hpr (b t) hlB' (hb t) (hv t)
          rw [neg_sq] at h2
          have h3 : exp (l ^ 2 * V) ≤ exp L := Real.exp_le_exp.2 hlV
          linarith
      _ = exp (L + L) := by
          have hE2 : exp L = 2 * Fintype.card T := by rw [hL, Real.exp_log (by positivity)]
          rw [Real.exp_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            mul_comm _ (2 : ℝ), ← hE2]
  have hpt : ∀ s r, ms b (fun i => sg (r i) * gw (pr i) (s i)) ≤
      R ^ 2 * (8 * L ^ 2) + (R ^ 2 * (4 * exp (-(2 * L)))) * exp (l * supAbs (X s r)) := by
    intro s r
    have h := sq_le_exp (l * supAbs (X s r)) (2 * L)
      (mul_nonneg hl0.le (supAbs_nonneg _)) (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg R)
    have e : R ^ 2 * (l * supAbs (X s r)) ^ 2 = supAbs (X s r) ^ 2 := by
      rw [hl]; field_simp
    rw [e] at h'
    change supAbs (X s r) ^ 2 ≤ _
    linarith
  refine (jexp_mono hpr hpt).trans ?_
  rw [jexp_add, jexp_const, jexp_mul_left]
  have hfin : exp (-(2 * L)) * exp (L + L) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h4 := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ R ^ 2 * (4 * exp (-(2 * L))) by positivity)
  have e : R ^ 2 * (4 * exp (-(2 * L))) * exp (L + L) = 4 * R ^ 2 := by
    calc _ = 4 * R ^ 2 * (exp (-(2 * L)) * exp (L + L)) := by ring
      _ = _ := by rw [hfin, mul_one]
  rw [e] at h4
  linarith

theorem max_sq {pr : Fin n → ℝ} (hpr : IsProb pr) (b : T → Fin n → ℝ) {B V : ℝ} (hB : 0 < B)
    (hV : 0 ≤ V) (hb : ∀ t i, |b t i| ≤ B * pr i) (hv : ∀ t, ∑ i, b t i ^ 2 / pr i ≤ V) :
    jexp pr (fun s r => ms b fun i => sg (r i) * gw (pr i) (s i)) ≤
      100 * (V * log (2 * Fintype.card T) + B ^ 2 * log (2 * Fintype.card T) ^ 2) := by
  set L := log (2 * Fintype.card T) with hL
  have hN : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hL1 : 1 / 2 ≤ L := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ 2 * Fintype.card T by
      linarith)
    have := Real.log_two_gt_d9
    rw [hL]; linarith
  have hL0 : 0 < L := by linarith
  set q := sqrt (V / L) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 * L = V := by
    rw [hq, Real.sq_sqrt (by positivity)]; field_simp
  have h := max_sq_aux hpr b (R := B + q) hL hL0.le (by positivity) (by linarith)
    (by rw [← hq2]; gcongr; linarith) hb hv
  refine h.trans ?_
  have h1 : (B + q) ^ 2 ≤ 2 * B ^ 2 + 2 * q ^ 2 := by nlinarith [sq_nonneg (B - q)]
  have h2 : 8 * L ^ 2 + 4 ≤ 24 * L ^ 2 := by nlinarith
  calc (B + q) ^ 2 * (8 * L ^ 2 + 4) ≤ (2 * B ^ 2 + 2 * q ^ 2) * (24 * L ^ 2) := by gcongr
    _ = 48 * ((q ^ 2 * L) * L + B ^ 2 * L ^ 2) := by ring
    _ ≤ _ := by
      rw [hq2]
      have : 0 ≤ V * L + B ^ 2 * L ^ 2 := by positivity
      linarith

end Contract

/-! ### Gaussian averaging -/

open ProbabilityTheory

theorem map_inner (z : Vec d) :
    (stdGaussian (Vec d)).map (fun g => ⟪z, g⟫) =
      (gaussianReal 0 1).map (fun x => ‖z‖ * x) := by
  rw [← coe_innerSL_apply ℝ, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))

theorem integral_inner (z : Vec d) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ g, f ⟪z, g⟫ ∂stdGaussian (Vec d) = ∫ x, f (‖z‖ * x) ∂gaussianReal 0 1 := by
  rw [← integral_map (f := f) (φ := fun g : Vec d => ⟪z, g⟫) (by fun_prop)
      hf.aestronglyMeasurable, map_inner,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem gauss_sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

theorem half_moment : ∫ x in Set.Ioi (0 : ℝ), x * exp (-(1 / 2) * x ^ 2) = 1 := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -exp (-(1 / 2) * x ^ 2)) (x * exp (-(1 / 2) * x ^ 2)) x := by
    intro x _
    have := (((hasDerivAt_pow 2 x).const_mul (-(1 / 2) : ℝ)).exp).neg
    convert this using 1
    simp
    ring
  have ht : Filter.Tendsto (fun x : ℝ => -exp (-(1 / 2) * x ^ 2)) Filter.atTop (nhds (-0)) :=
    (Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (by norm_num : (-(1 / 2) : ℝ) < 0))).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn ht]
  simp

noncomputable def gc : ℝ := 2 / sqrt (2 * π)

theorem gc_pos : 0 < gc := by unfold gc; positivity

theorem gauss_abs : ∫ x, |x| ∂gaussianReal 0 1 = gc := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (sqrt (2 * π))⁻¹ * (|x| * exp (-(1 / 2) * |x| ^ 2)) := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, sq_abs, NNReal.coe_one, mul_one, sub_zero]
    rw [show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  rw [e, integral_const_mul, integral_comp_abs (f := fun x => x * exp (-(1 / 2) * x ^ 2)),
    half_moment, gc]
  ring

theorem one_le_gc : 1 ≤ 4 * gc ^ 2 := by
  unfold gc
  rw [div_pow, Real.sq_sqrt (by positivity), mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

noncomputable def averaging (d : ℕ) : Averaging d where
  μ := stdGaussian (Vec d)
  prob := inferInstance
  c := gc
  c_pos := gc_pos
  integrable := (memLp_two_iff_integrable_sq_norm (by fun_prop)).1
    (IsGaussian.memLp_two_id (μ := stdGaussian (Vec d)))
  norm_eq z := by
    rw [integral_inner z (fun x => |x|) (by fun_prop)]
    simp only [abs_mul, abs_norm]
    rw [integral_const_mul, gauss_abs, mul_comm]
  second z := by
    rw [integral_inner z (fun x => x ^ 2) (by fun_prop)]
    simp only [mul_pow]
    rw [integral_const_mul, gauss_sq, mul_one]
    exact le_mul_of_one_le_left (sq_nonneg _) one_le_gc

end ProbAux

open ProbAux

theorem bexp_one {pr : Fin n → ℝ} : bexp pr (fun _ => 1) = 1 := bexp_const pr 1

theorem bexp_weight {pr : Fin n → ℝ} (hpr : IsProb pr) (i : Fin n) :
    bexp pr (fun s => bernWeight pr s i) = 1 := bexp_gw hpr i

theorem expectedSize_eq (pr : Fin n → ℝ) : expectedSize pr = ∑ i, pr i := by
  change bexp pr (fun s => ((univ.filter fun i => s i = true).card : ℝ)) = _
  rw [bexp_congr pr (g := fun s => ∑ i, if s i then (1 : ℝ) else 0) fun s => by
    rw [Finset.card_filter]; push_cast; rfl]
  rw [bexp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bexp_coord pr i fun b => if b then (1 : ℝ) else 0]
  simp [cm]

/-- Markov's inequality for an event. -/
theorem prob_ge_of_bexp {pr : Fin n → ℝ} (hpr : IsProb pr) {Z : (Fin n → Bool) → ℝ}
    (hZ : ∀ s, 0 ≤ Z s) {ε : ℝ} (hε : 0 < ε) {E : (Fin n → Bool) → Prop}
    (hE : ∀ s, Z s ≤ ε → E s) : 1 - bexp pr Z / ε ≤ prob pr E := by
  classical
  rw [← bexp_one (pr := pr), div_eq_inv_mul, ← bexp_mul_left, ← bexp_sub]
  unfold bexp prob
  refine Finset.sum_le_sum fun s _ => ?_
  have hp := bernProb_nonneg hpr s
  have hz : 0 ≤ ε⁻¹ * Z s := mul_nonneg (inv_nonneg.2 hε.le) (hZ s)
  split_ifs with h
  · nlinarith
  · have hlt : ε < Z s := lt_of_not_ge fun h' => h (hE s h')
    have : 1 ≤ ε⁻¹ * Z s := by
      rw [← div_eq_inv_mul, le_div_iff₀ hε]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith)

/-- Symmetrization and contraction combined, in mean square. For a finite family of vectors
`θ t`, the mean square of the supremum of the sampling error of `∑ i, c i * |θ t i|` is
controlled by that of the signed linear sum. -/
theorem symm_contract {T : Type} [Fintype T] [Nonempty T] {pr : Fin n → ℝ} (hpr : IsProb pr)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (θ : T → Fin n → ℝ) :
    bexp pr (fun s => supAbs (fun t => ∑ i, (bernWeight pr s i - 1) * (c i * |θ t i|)) ^ 2) ≤
      64 * bexp pr (fun s => sexp fun σ =>
        supAbs (fun t => ∑ i, σ i * bernWeight pr s i * (c i * θ t i)) ^ 2) := by
  have h := symm_contract_aux hpr fun t i => c i * θ t i
  have e : (fun t i => |c i * θ t i|) = fun t i => c i * |θ t i| := by
    funext t i; rw [abs_mul, abs_of_nonneg (hc i)]
  rw [e] at h
  exact h

/-- Mean square of the maximum of signed sums. Each term `bernWeight pr s i * b t i` is at most
`B` in absolute value and `∑ i, b t i ^ 2 / pr i` is at most `V`. -/
theorem bexp_supAbs_sq_le {T : Type} [Fintype T] [Nonempty T] {pr : Fin n → ℝ}
    (hpr : IsProb pr) (b : T → Fin n → ℝ) {B V : ℝ} (hB : 0 < B) (hV : 0 ≤ V)
    (hb : ∀ t i, |b t i| ≤ B * pr i) (hv : ∀ t, ∑ i, b t i ^ 2 / pr i ≤ V) :
    bexp pr (fun s => sexp fun σ =>
        supAbs (fun t => ∑ i, σ i * bernWeight pr s i * b t i) ^ 2) ≤
      100 * (V * log (2 * Fintype.card T) + B ^ 2 * log (2 * Fintype.card T) ^ 2) :=
  max_sq hpr b hB hV hb hv

/-- Second moment of a signed vector sum under a positive semidefinite quadratic form. -/
theorem bexp_quad_le {pr : Fin n → ℝ} (hpr : IsProb pr) (u : Fin n → Vec d) (A : Mat d) :
    bexp pr (fun s => sexp fun σ => quad A (∑ i, (σ i * bernWeight pr s i) • u i)) =
      ∑ i, quad A (u i) / pr i :=
  jexp_quad hpr u A

theorem nonempty_averaging (d : ℕ) : Nonempty (Averaging d) := ⟨averaging d⟩

end RidgeLewis
