import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

noncomputable section

namespace LDF

open Real

/-- The n = 0 term vanishes since division is total in Lean. -/
def mode (t : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)^2) * exp (-((n : ℝ)^2) * (π^2 * t))

def survival (t : ℝ) : ℝ := (6 / π^2) * ∑' n : ℕ, mode t n

def F (t : ℝ) : ℝ := 1 - survival t

def G (k t : ℝ) : ℝ := 1 - exp (-k * t)

def E (k : ℝ) : ℝ := sSup ((fun t : ℝ => |F t - G k t|) '' Set.Ioi 0)

theorem mode_nonneg (t : ℝ) (n : ℕ) : 0 ≤ mode t n := by
  unfold mode
  positivity

theorem mode_summable {t : ℝ} (ht : 0 ≤ t) : Summable (mode t) := by
  apply hasSum_zeta_two.summable.of_nonneg_of_le (mode_nonneg t)
  intro n
  unfold mode
  apply mul_le_of_le_one_right (by positivity)
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem F_zero : F 0 = 0 := by
  simp only [F, survival, mode, mul_zero, exp_zero, mul_one, hasSum_zeta_two.tsum_eq]
  field_simp
  norm_num

theorem survival_le_first_exp {t : ℝ} (ht : 0 ≤ t) :
    survival t ≤ exp (-(π^2 * t)) := by
  have h := hasSum_zeta_two.mul_right (exp (-(π^2 * t)))
  have hs : (∑' n, mode t n) ≤ (π^2 / 6) * exp (-(π^2 * t)) := by
    rw [← h.tsum_eq]
    apply (mode_summable ht).tsum_le_tsum _ h.summable
    intro n
    cases n with
    | zero => simp [mode]
    | succ m =>
      unfold mode
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      have hm : 1 ≤ ((m + 1 : ℕ) : ℝ)^2 := by
        norm_cast
        exact Nat.one_le_pow _ _ (by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ π^2 * t by positivity)]
  unfold survival
  calc
    _ ≤ (6 / π^2) * ((π^2 / 6) * exp (-(π^2 * t))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

theorem F_mem_Ioo {t : ℝ} (ht : 0 < t) : F t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlt : survival t < 1 :=
    (survival_le_first_exp ht.le).trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hfirst : 0 < mode t 1 := by
    unfold mode
    positivity
  have hpos : 0 < ∑' n, mode t n :=
    hfirst.trans_le ((mode_summable ht.le).le_tsum 1 (fun n _ => mode_nonneg t n))
  have : 0 < survival t := mul_pos (by positivity) hpos
  exact ⟨sub_pos.mpr hlt, sub_lt_self _ this⟩

end LDF
