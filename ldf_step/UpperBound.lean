import LDF
import PolynomialBound

noncomputable section

namespace LDF

open Real

private def xOf (t : ℝ) : ℝ := exp (-(π^2 * t) / 27)

private theorem x_pow (t : ℝ) (n : ℕ) :
    xOf t ^ n = exp (-(π^2 * t) / 27 * (n : ℝ)) :=
  (exp_mul_natCast _ _).symm

private theorem pi_sq_bounds : (3.1415 : ℝ)^2 < π^2 ∧ π^2 < (3.1416 : ℝ)^2 :=
  ⟨pow_lt_pow_left₀ pi_gt_d4 (by norm_num) (by decide),
   pow_lt_pow_left₀ pi_lt_d4 pi_nonneg (by decide)⟩

private theorem partialMass_le_survival {t : ℝ} (ht : 0 ≤ t) :
    partialMass (xOf t) ≤ survival t := by
  have hw : (6079 / 10000 : ℝ) ≤ 6 / π^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [pi_sq_bounds.2]
  have hmode (n : ℕ) : xOf t ^ (27 * n^2) / (n : ℝ)^2 = mode t n := by
    rw [x_pow]
    unfold mode
    push_cast
    have h : -(π^2 * t) / 27 * (27 * (n : ℝ)^2) = -((n : ℝ)^2) * (π^2 * t) := by ring
    rw [h]
    ring
  simp only [partialMass, hmode, survival]
  apply mul_le_mul hw _ (Finset.sum_nonneg (fun n _ => mode_nonneg t n)) (by positivity)
  exact (mode_summable ht).sum_le_tsum _ (fun n _ => mode_nonneg t n)

private theorem survival_le_x27 {t : ℝ} (ht : 0 ≤ t) : survival t ≤ xOf t ^ 27 := by
  rw [x_pow]
  convert survival_le_first_exp ht using 2
  push_cast
  ring

private theorem signed_bounds {t : ℝ} (ht : 0 ≤ t) :
    |F t - G 15 t| ≤ 17039 / 100000 := by
  have hx : 0 ≤ xOf t := (exp_pos _).le
  have hx' : xOf t ≤ 1 := exp_le_one_iff.mpr (by
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact neg_nonpos.mpr (by positivity))
  obtain ⟨hp, _, hn⟩ := polynomial_bounds hx hx'
  have hexp : xOf t ^ 42 ≤ exp (-15 * t) ∧ exp (-15 * t) ≤ xOf t ^ 41 := by
    simp only [x_pow, Nat.cast_ofNat, exp_le_exp]
    have h₁ : 15 ≤ π^2 / 27 * 42 := by linarith [pi_sq_bounds.1]
    have h₂ : π^2 / 27 * 41 ≤ 15 := by linarith [pi_sq_bounds.2]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h₁ ht]
    · linarith only [mul_le_mul_of_nonneg_right h₂ ht]
  have hsurv := survival_le_x27 ht
  have hmass := partialMass_le_survival ht
  rw [F, G, abs_le]
  constructor <;> linarith

theorem E15_le : E 15 ≤ 17039 / 100000 := by
  apply csSup_le
  · exact ⟨_, 1, (by norm_num : (0 : ℝ) < 1), rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact signed_bounds (le_of_lt ht)

theorem E15_lt : E 15 < 1704 / 10000 :=
  E15_le.trans_lt (by norm_num)

/-- The competitor has exactly the polynomial remainder x^42. -/
def competitor : ℝ := (42 / 27) * π^2

theorem competitor_pos : 0 < competitor := by unfold competitor; positivity

theorem E_competitor_le : E competitor ≤ 169 / 1000 := by
  apply csSup_le
  · exact ⟨_, 1, (by norm_num : (0 : ℝ) < 1), rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : 0 ≤ t := le_of_lt ht
    have hx : 0 ≤ xOf t := (exp_pos _).le
    have hx' : xOf t ≤ 1 := exp_le_one_iff.mpr (by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      exact neg_nonpos.mpr (by positivity))
    obtain ⟨_, hp, hn⟩ := polynomial_bounds hx hx'
    have hmass := partialMass_le_survival ht'
    have hsurv := survival_le_x27 ht'
    have hg : exp (-competitor * t) = xOf t ^ 42 := by
      rw [x_pow, competitor]
      congr 1
      push_cast
      ring
    change |F t - G competitor t| ≤ 169 / 1000
    rw [F, G, hg, abs_le]
    constructor <;> linarith

#print axioms F_mem_Ioo
#print axioms E15_lt

end LDF
