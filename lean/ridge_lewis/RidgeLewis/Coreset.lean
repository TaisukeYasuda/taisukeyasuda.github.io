import RidgeLewis.Prob
import RidgeLewis.Bicriteria
import RidgeLewis.Online
import RidgeLewis.Exist
import RidgeLewis.CoreAuxMain

namespace RidgeLewis

open Real Finset Module
open scoped RealInnerProductSpace

variable {n d : ℕ} {p lam : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ}

/-- Oversampling form of the `p = 1` coreset theorem (Theorem 4.4(c), Corollary 5.5). -/
theorem coreset_one_oversample :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {lam ε α : ℝ} {a : Fin n → Vec d} {w pr : Fin n → ℝ},
      Setting 1 lam a → IsRLW 1 lam a w → 1 ≤ k → 0 < opt 1 a k →
      opt 1 a k ≤ lam * k → lam * k ≤ 2 * opt 1 a k → 0 < ε → ε < 1 / 2 →
      C * log (2 * n) / ε ^ 2 ≤ α →
      (∀ i, min 1 (α * w i) ≤ pr i ∧ pr i ≤ 1) →
      9 / 10 ≤ prob pr fun s => IsCoreset 1 a k ε (bernWeight pr s) := by
  exact ⟨10 ^ 10, by norm_num, fun hs hw hk hopt h1 h2 hε hε2 hα hpr =>
    CoreAux.oversample hs hw hk hopt h1 h2 hε hε2 hα hpr⟩

/-- Theorem 4.5 for `p = 1`, with independent sampling and success probability `9/10`. -/
theorem coreset_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {lam ε : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      Setting 1 lam a → IsRLW 1 lam a w → 1 ≤ k → 0 < opt 1 a k →
      opt 1 a k ≤ lam * k → lam * k ≤ 2 * opt 1 a k → 0 < ε → ε < 1 / 2 →
      let pr := fun i => min 1 (C * log (2 * n) / ε ^ 2 * w i)
      9 / 10 ≤ prob pr (fun s => IsCoreset 1 a k ε (bernWeight pr s)) ∧
        expectedSize pr ≤ 2 * C * k * log (2 * n) / ε ^ 2 := by
  refine ⟨10 ^ 10, by norm_num, ?_⟩
  intro n d k lam ε a w hs hw hk hopt h1 h2 hε hε2
  refine ⟨CoreAux.oversample hs hw hk hopt h1 h2 hε hε2 le_rfl
    fun i => ⟨le_rfl, min_le_left _ _⟩, ?_⟩
  refine (CoreAux.size_le _ w).trans ?_
  have hL : 0 ≤ log (2 * n) := le_trans (by norm_num) (CoreAux.half_le_log_n (CoreAux.n_pos hopt))
  calc 10 ^ 10 * log (2 * n) / ε ^ 2 * mass w
      ≤ 10 ^ 10 * log (2 * n) / ε ^ 2 * (2 * k) :=
        mul_le_mul_of_nonneg_left (CoreAux.mass_one hs hw h1) (by positivity)
    _ = _ := by ring

/-- Corollary 5.6 for `p = 1`. -/
theorem online_coreset_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d k : ℕ} {lam ε : ℝ} {a : Fin n → Vec d} {w : Fin n → ℝ},
      Setting 1 lam a → IsOnline 1 lam a w → 1 ≤ k → 0 < opt 1 a k →
      opt 1 a k ≤ 2 * (lam * k) → lam * k ≤ opt 1 a k → 0 < ε → ε < 1 / 2 →
      let pr := fun i => min 1 (C * log (2 * n) / ε ^ 2 * w i)
      9 / 10 ≤ prob pr (fun s => IsCoreset 1 a k ε (bernWeight pr s)) ∧
        expectedSize pr ≤ C ^ 2 * k * log (2 * n) * log (2 * k + cost 1 a ⊥ / lam) / ε ^ 2 := by
  obtain ⟨C₁, hC₁, hmass⟩ := online_mass_opt 1 le_rfl
  refine ⟨10 ^ 10 + C₁, by positivity, ?_⟩
  intro n d k lam ε a w hs hw hk hopt h1 h2 hε hε2
  set C : ℝ := 10 ^ 10 + C₁ with hC
  have hC0 : (10 : ℝ) ^ 10 ≤ C := by rw [hC]; linarith
  have hCpos : 0 < C := by linarith
  have hL : 0 ≤ log (2 * n) := le_trans (by norm_num) (CoreAux.half_le_log_n (CoreAux.n_pos hopt))
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlam := hs.lam_pos
  have hα : 10 ^ 10 * log (2 * n) / ε ^ 2 ≤ C * log (2 * n) / ε ^ 2 := by gcongr
  have hα0 : 0 ≤ C * log (2 * n) / ε ^ 2 := by positivity
  constructor
  · have hs' : Setting 1 (opt 1 a k / k) a := ⟨le_rfl, by positivity, hs.ne_zero⟩
    obtain ⟨ws, hws⟩ := exists_rlw hs'
    have hle : lam ≤ opt 1 a k / k := (le_div_iff₀ hk0).2 h2
    have heq : opt 1 a k / k * k = opt 1 a k := div_mul_cancel₀ _ hk0.ne'
    refine CoreAux.oversample hs' hws hk hopt heq.ge (by rw [heq]; linarith) hε hε2 hα
      fun i => ⟨min_le_min le_rfl ?_, min_le_left _ _⟩
    have := dom_le_two hs (by norm_num) le_rfl (online_oneSided hs hw) hle hws i
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this hα0
  · refine (CoreAux.size_le _ w).trans ?_
    have hm := hmass hs hw hk
    have hc0 : 0 ≤ cost 1 a ⊥ / lam := div_nonneg (cost_nonneg _ _ _) hlam.le
    set L := log (2 * k + cost 1 a ⊥ / lam)
    have hL2 : 1 / 2 ≤ L := CoreAux.half_le_log (by linarith)
    have ho : opt 1 a k / lam ≤ 2 * k := (div_le_iff₀ hlam).2 (by linarith)
    have hm' : mass w ≤ C * k * L := by
      rw [mul_div_assoc] at hm
      have : (8 : ℝ) * k ≤ 10 ^ 10 * k * L := by
        have := mul_le_mul_of_nonneg_left hL2 hk0.le
        nlinarith
      rw [hC]
      linarith
    calc C * log (2 * n) / ε ^ 2 * mass w ≤ C * log (2 * n) / ε ^ 2 * (C * k * L) :=
          mul_le_mul_of_nonneg_left hm' hα0
      _ = _ := by ring

end RidgeLewis
