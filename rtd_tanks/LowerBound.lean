import RTD

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace RTD

theorem tank_laplace {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    laplace (tank n) s = ((n:ℝ) / (n+s))^n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr : 0 < (n:ℝ) + s := by linarith
  have hG := (Gamma_pos_of_pos hn').ne'
  unfold laplace
  calc
    _ = ∫ t in Ioi (0:ℝ), ((n:ℝ)^n / Gamma n) *
        (t ^ ((n:ℝ)-1) * exp (-(((n:ℝ)+s)*t))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [tank, gammaPDFReal, ite_eq_left (le_of_lt (show 0 < t from ht)), Real.rpow_natCast]
      rw [show -(((n:ℝ)+s)*t) = -(s*t) + -((n:ℝ)*t) by ring, exp_add]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hn' hr, Real.rpow_natCast,
        div_pow, div_pow, one_pow]
      field_simp

private theorem weighted_integrable {u : ℝ → ℝ} (hu : IntegrableOn u (Ioi 0))
    {s : ℝ} (hs : 0 ≤ s) : IntegrableOn (fun t => exp (-(s*t))*u t) (Ioi 0) := by
  apply hu.bdd_mul (c := 1) (by fun_prop)
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ fun t ht => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hs (le_of_lt ht))

theorem witness_le {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    {s : ℝ} (hs : 0 ≤ s) : |laplace f s - laplace g s| ≤ 2 * tv f g := by
  rw [laplace, laplace, ← integral_sub (weighted_integrable hf hs) (weighted_integrable hg hs)]
  unfold tv
  rw [show ∀ a : ℝ, 2*(a/2) = a by intro a; ring]
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), |exp (-(s*t))*f t - exp (-(s*t))*g t| := abs_integral_le_integral_abs
    _ ≤ _ := by
      apply integral_mono_ae ((weighted_integrable hf hs).sub (weighted_integrable hg hs)).abs
        (hf.sub hg).abs
      change ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), |exp (-(s*t))*f t - exp (-(s*t))*g t| ≤ |f t - g t|
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun t ht => by
        rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by
          exact neg_nonpos.mpr (mul_nonneg hs (le_of_lt ht))))

private theorem closed_at_four : 101/1000 < transfer 2 4 ∧ transfer 2 4 < 103/1000 := by
  have e2 : exp (-(2:ℝ)) = (exp 1 ^ 2)⁻¹ := by
    rw [exp_neg, ← exp_natCast_mul]; norm_num
  have e6 : exp (-(6:ℝ)) = (exp 1 ^ 6)⁻¹ := by
    rw [exp_neg, ← exp_natCast_mul]; norm_num
  have eL : 2718/1000 < exp 1 := by linarith [exp_one_gt_d9]
  have eU : exp 1 < 2719/1000 := by linarith [exp_one_lt_d9]
  have sqL := pow_lt_pow_left₀ eL (by norm_num) (n := 2) (by decide)
  have sqU := pow_lt_pow_left₀ eU (exp_pos _).le (n := 2) (by decide)
  have small : exp (-(6:ℝ)) < 1/100 := by
    rw [e6, inv_lt_comm₀ (by positivity) (by norm_num)]
    have power := pow_lt_pow_left₀ eL (by norm_num) (n := 6) (by decide)
    norm_num at power ⊢
    linarith
  have little : 135/1000 < exp (-(2:ℝ)) ∧ exp (-(2:ℝ)) < 136/1000 := by
    rw [e2]
    constructor
    · rw [lt_inv_comm₀ (by norm_num) (by positivity)]
      norm_num at sqU ⊢
      linarith
    · rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      norm_num at sqL ⊢
      linarith
  unfold transfer
  norm_num
  constructor
  · apply (lt_div_iff₀ (by linarith)).mpr
    linarith [little.1,exp_pos (-(6:ℝ))]
  · apply (div_lt_iff₀ (by linarith)).mpr
    linarith [little.2]

private theorem quadratic_binomial (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    1 + n*x + (n:ℝ)*(n-1)*x^2/2 ≤ (1+x)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have step := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+x)
    cases n with
    | zero => norm_num at *
    | succ m =>
      push_cast at *
      have rem : 0 ≤ (m:ℝ)*((m:ℝ)+1)*x^3 := by positivity
      rw [pow_succ (1+x) (m+1)]
      nlinarith only [step,rem]

private theorem many_tanks {n : ℕ} (hn : 3 ≤ n) :
    ((n:ℝ)/(n+4))^n ≤ 3/31 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have bound := quadratic_binomial n (4/(n:ℝ)) (by positivity)
  rw [show (n:ℝ)/(n+4) = (1+4/(n:ℝ))⁻¹ by field_simp, inv_pow]
  apply (inv_le_comm₀ (by positivity) (by norm_num)).mpr
  calc
    _ ≤ 1 + (n:ℝ)*(4/n) + (n:ℝ)*(n-1)*(4/n)^2/2 := by
      field_simp
      nlinarith
    _ ≤ _ := bound

private theorem separation_four (n : ℕ) (hn : 0 < n) :
    1/500 < |transfer 2 4 - tankTransform n 4| / 2 := by
  obtain ⟨hL,hU⟩ := closed_at_four
  unfold tankTransform
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num <;>
      linarith [neg_le_abs (transfer 2 4 - 1/5), neg_le_abs (transfer 2 4 - (2/6)^2)]
  · norm_num only [Nat.cast_ofNat]
    linarith [many_tanks h, le_abs_self (transfer 2 4 - ((n:ℝ)/(n+4))^n)]

theorem pe_two_dual (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (1/500) < dualTV 2 n := by
  let a : ℕ →₀ ℝ := Finsupp.single 4 1
  have ha : admissible a := by
    intro z hz
    simp [a, Finsupp.sum_single_index, abs_of_nonneg hz.1, pow_le_one₀ hz.1 hz.2]
  refine lt_of_lt_of_le ?_ (le_iSup (fun b : {b : ℕ →₀ ℝ // admissible b} =>
      ENNReal.ofReal (|b.val.sum (fun j c => c*(transfer 2 j-tankTransform n j))|/2)) ⟨a,ha⟩)
  have key := separation_four n hn
  simp [a, Finsupp.sum_single_index]
  simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr key

theorem pe_two_all_tanks {f : ℝ → ℝ} (hf : IsOutlet 2 f) (n : ℕ) (hn : 0 < n) :
    1/500 < tv f (tank n) := by
  have hw := witness_le hf.integrable (tank_integrable hn).integrableOn (s:=4) (by norm_num)
  rw [hf.transform_eq 4 (by norm_num), tank_laplace hn (by norm_num)] at hw
  have sep := separation_four n hn
  simp only [tankTransform, Nat.cast_ofNat] at sep
  linarith

#print axioms pe_two_dual
#print axioms pe_two_all_tanks
end RTD
