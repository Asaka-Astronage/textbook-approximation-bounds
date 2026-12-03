import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace RTD

def tank (n : ℕ) : ℝ → ℝ := gammaPDFReal n n

def tv (f g : ℝ → ℝ) : ℝ := (∫ t in Ioi (0 : ℝ), |f t - g t|) / 2

def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), exp (-(s*t)) * f t

def transfer (p s : ℝ) : ℝ :=
  let q := sqrt (1 + 4*s/p)
  4*q*exp (p*(1-q)/2) / ((1+q)^2-(1-q)^2*exp (-(p*q)))

/-- Unit-ball polynomials in exp(-t), represented as finitely supported coefficients. -/
def admissible (a : ℕ →₀ ℝ) : Prop :=
  ∀ z ∈ Icc (0:ℝ) 1, |a.sum (fun j c => c * z^j)| ≤ 1

def tankTransform (n j : ℕ) : ℝ := ((n:ℝ)/(n+j))^n

/-- Dual total variation, in ENNReal so the supremum has no boundedness side condition. -/
def dualTV (p : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : {a : ℕ →₀ ℝ // admissible a},
    ENNReal.ofReal (|a.val.sum (fun j c => c * (transfer p j - tankTransform n j))| / 2)

/-- Transfer-function specification of the closed-outlet probability density. -/
structure IsOutlet (p : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (Ioi 0)
  nonnegative : ∀ t ∈ Ioi 0, 0 ≤ f t
  transform_eq : ∀ s : ℝ, 0 ≤ s → laplace f s = transfer p s

theorem tank_nonnegative {n : ℕ} (hn : 0 < n) (t : ℝ) : 0 ≤ tank n t :=
  gammaPDFReal_nonneg (by exact_mod_cast hn) (by exact_mod_cast hn) t

theorem tank_has_mass_one {n : ℕ} (hn : 0 < n) :
    (∫⁻ t, ENNReal.ofReal (tank n t)) = 1 :=
  lintegral_gammaPDF_eq_one (by exact_mod_cast hn) (by exact_mod_cast hn)

theorem tank_integrable {n : ℕ} (hn : 0 < n) : Integrable (tank n) := by
  refine ⟨(measurable_gammaPDFReal n n).aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (tank_nonnegative hn _), tank_has_mass_one hn, ENNReal.one_lt_top]

theorem tank_formula (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    tank (m+1) t = ((m:ℝ)+1)^(m+1) / (m.factorial : ℝ) * t^m *
      exp (-(((m:ℝ)+1)*t)) := by
  simp only [tank, gammaPDFReal, ite_eq_left ht, Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, Real.Gamma_nat_eq_factorial]
  rw [show (m : ℝ) + 1 = ((m+1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]

end RTD
