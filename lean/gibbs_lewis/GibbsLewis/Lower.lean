import GibbsLewis.Common
import GibbsLewis.LowerMain
import GibbsLewis.LowerSharp

namespace GibbsLewis

open MeasureTheory Real

variable {n d : ℕ}

/-- Lower bound on the covariance in Lewis coordinates: `λ_min(Σ)^(p/2) ≥ 1/p`. -/
theorem lower_bound_cov (p : ℝ) (hp : 1 ≤ p) (hp2 : p ≤ 2) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) (v : Vec d) (hv : dot v v = 1) :
    1 / p ≤ gibbsExp (frameEnergy p u w) (fun x => dot v x ^ 2) ^ (p / 2) :=
  LowerAux.cov_bound hp hp2 hF hv

/-- Lower bound on `p`-th moments in Lewis coordinates. -/
theorem lower_bound (p : ℝ) (hp : 1 ≤ p) (hp2 : p ≤ 2) {u : Fin n → Vec d} {w : Fin n → ℝ}
    (hF : IsFrame u w) (v : Vec d) (hv : dot v v = 1) :
    1 / 3 ≤ p * gibbsExp (frameEnergy p u w) (fun x => |dot v x| ^ p) := by
  have h := LowerAux.moment_of_cert hp hp2 hF hv LowerAux.good1_clip LowerAux.good1_dclip
    LowerAux.piecewise_clip (α := 1) (β := 3 / 2) (γ := 1 / 2) (by norm_num)
    (by norm_num) (LowerAux.clip_cert (by linarith) hp2)
  norm_num at h
  exact h

/-- A sharper constant for `lower_bound`, from the test function `z (1 + |z|)^(p/2 - 1)`. -/
theorem lower_bound_sharp (p : ℝ) (hp : 1 ≤ p) (hp2 : p ≤ 2) {u : Fin n → Vec d}
    {w : Fin n → ℝ} (hF : IsFrame u w) (v : Vec d) (hv : dot v v = 1) :
    5 / 8 ≤ p * gibbsExp (frameEnergy p u w) (fun x => |dot v x| ^ p) := by
  have h := LowerAux.moment_of_cert hp hp2 hF hv (LowerAux.good1_soft hp2)
    (LowerAux.good1_dsoft hp hp2) (LowerAux.piecewise_soft p) (α := 7 / 8) (β := 1) (γ := 1 / 4)
    (by norm_num) (by norm_num) (LowerAux.soft_cert hp hp2)
  norm_num at h
  exact h

end GibbsLewis
