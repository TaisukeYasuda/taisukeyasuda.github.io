import GibbsLewis.Upper
import GibbsLewis.Lower
import GibbsLewis.Reduce

/-! # Main theorems -/

namespace GibbsLewis

variable {n d : ℕ}

/-- For `1 ≤ p ≤ 2`, `p` times the Gibbs score of each row is within constant factors of its
Lewis weight. -/
theorem gibbs_score_bounds (p : ℝ) (hp : 1 ≤ p) (hp2 : p ≤ 2) {a : Fin n → Vec d}
    {w : Fin n → ℝ} (h : IsLewisWeights p a w) (i : Fin n) :
    5 / 8 * w i ≤ p * gibbsScore p a i ∧ p * gibbsScore p a i ≤ 3 / (p + 1) * w i := by
  obtain ⟨u, hF, hs⟩ := exists_frame_of_lewis p (by linarith) h
  have hw := (h.pos i).le
  have hlo := mul_le_mul_of_nonneg_left (lower_bound_sharp p hp hp2 hF (u i) (hF.unit i)) hw
  have hup : p * gibbsExp (frameEnergy p u w) (fun x => |dot (u i) x| ^ p) ≤ 3 / (p + 1) := by
    rcases hp2.lt_or_eq with hlt | rfl
    · exact upper_bound p (by linarith) hlt hF (u i) (hF.unit i)
    · rw [score_two hF (u i) (hF.unit i)]; norm_num
  have hup' := mul_le_mul_of_nonneg_left hup hw
  rw [hs i, mul_left_comm]
  constructor <;> linarith

/-- The upper bound holds for all `0 < p < 2`. -/
theorem gibbs_score_upper (p : ℝ) (hp : 0 < p) (hp2 : p < 2) {a : Fin n → Vec d}
    {w : Fin n → ℝ} (h : IsLewisWeights p a w) (i : Fin n) :
    p * gibbsScore p a i ≤ 3 / (p + 1) * w i := by
  obtain ⟨u, hF, hs⟩ := exists_frame_of_lewis p hp h
  have := mul_le_mul_of_nonneg_left (upper_bound p hp hp2 hF (u i) (hF.unit i)) (h.pos i).le
  rw [hs i, mul_left_comm]
  linarith

/-- At `p = 2`, twice the Gibbs score is exactly the leverage score. -/
theorem gibbs_score_two {a : Fin n → Vec d} {w : Fin n → ℝ} (h : IsLewisWeights 2 a w)
    (i : Fin n) : 2 * gibbsScore 2 a i = w i := by
  obtain ⟨u, hF, hs⟩ := exists_frame_of_lewis 2 two_pos h
  rw [hs i, mul_left_comm, score_two hF (u i) (hF.unit i), mul_one]

open UpperAux UpperAux.Ctx in
/-- Upper bound on the covariance in Lewis coordinates:
`‖Σ‖^(p/2) ≤ 3 / (p (p+1) κ_p)`. -/
theorem upper_bound_cov (p : ℝ) (hp : 0 < p) (hp2 : p < 2) {u : Fin n → Vec d}
    {w : Fin n → ℝ} (hF : IsFrame u w) (v : Vec d) (hv : dot v v = 1) :
    gibbsExp (frameEnergy p u w) (fun x => dot v x ^ 2) ^ (p / 2) ≤
      3 / (p * (p + 1) * gaussMoment p) := by
  choose ν hν using fun i => exists_mixingLaw p (w i) hp hp2 (hF.pos i)
  have C : Ctx p u w ν := ⟨hp, hp2, hF, hν⟩
  have hT := frame_mass_pos p hp hF
  have hcov := close hF (q := p / 2) (by linarith) (by linarith) (cov u ν)
    (fun v hv => C.cov_step hv) hv
  rw [C.total_mass, ENNReal.toReal_ofReal hT.le] at hcov
  have hN : cov u ν v = ∫ x, dot v x ^ 2 * Real.exp (-frameEnergy p u w x) := by
    have h := C.wint_mom v (r := 2) two_pos (by norm_num)
    have h0 : 0 ≤ ∫ x, mom v 2 x * Real.exp (-frameEnergy p u w x) :=
      MeasureTheory.integral_nonneg fun x => mul_nonneg (mom_nonneg v 2 x) (Real.exp_pos _).le
    simp only [gaussMoment_two, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, mul_one] at h
    rw [cov, h, ENNReal.toReal_ofReal h0]
    simp [mom]
  have hle : gibbsExp (frameEnergy p u w) (fun x => dot v x ^ 2) ≤ target p := by
    rw [gibbsExp, div_le_iff₀ hT, ← hN]; exact hcov
  have h0 : 0 ≤ gibbsExp (frameEnergy p u w) (fun x => dot v x ^ 2) :=
    div_nonneg (MeasureTheory.integral_nonneg fun x => by positivity) hT.le
  refine (Real.rpow_le_rpow h0 hle (by linarith)).trans_eq ?_
  rw [target_rpow hp, cst, inv_div]

end GibbsLewis
