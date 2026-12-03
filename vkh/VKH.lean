import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace VKH
open Real Set

/-- The flux of the constant-potential Dirichlet film, at positive argument. -/
noncomputable def flux (z : ℝ) := z * cosh z / sinh z

theorem flux_eq (z : ℝ) : flux z = z / tanh z := by
  rw [flux, Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]

theorem flux_strictMono : StrictMonoOn flux (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt flux (((cosh x + x * sinh x) * sinh x -
        (x * cosh x) * cosh x) / (sinh x)^2) x := by
    unfold flux
    simpa [Pi.mul_def, Pi.div_def, id_def] using (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).div
      (Real.hasDerivAt_sinh x) (ne_of_gt (Real.sinh_pos_iff.mpr hx)))
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(hd x hp).deriv]
    apply div_pos _ (sq_pos_of_pos (Real.sinh_pos_iff.mpr hp))
    have hh := Real.self_lt_sinh_iff.mpr (show 0 < 2*x by linarith)
    rw [Real.sinh_two_mul] at hh
    nlinarith [congrArg (fun r : ℝ => x * r) (Real.cosh_sq_sub_sinh_sq x)]

noncomputable def Phi (M q E : ℝ) :=
  let z := Real.sqrt (M * ((1 + q - E) / q))
  if z = 0 then 1 else flux z

theorem phi_antitone {M q : ℝ} (hM : 0 < M) (hq : 0 < q) :
    AntitoneOn (Phi M q) (Iio (1+q)) := by
  intro a ha b hb hab
  have hpos : ∀ {t : ℝ}, t < 1+q → 0 < M * ((1+q-t)/q) :=
    fun h => mul_pos hM (div_pos (sub_pos.mpr h) hq)
  simp only [Phi, ne_of_gt (Real.sqrt_pos.2 (hpos ha)),
    ne_of_gt (Real.sqrt_pos.2 (hpos hb)), ite_false]
  exact flux_strictMono.monotoneOn (Real.sqrt_pos.2 (hpos hb))
    (Real.sqrt_pos.2 (hpos ha)) (Real.sqrt_le_sqrt (by
      gcongr))

/-- E has the strict Dirichlet flux comparison with its own interface
potential. V solves the actual VKH equation. All monotonicity is proved here. -/
theorem strict_underestimate {M q E V : ℝ} (hM : 0 < M) (hq : 0 < q)
    (hE : E < 1+q) (hV : V < 1+q) (hfix : V = Phi M q V)
    (hcomparison : Phi M q E < E) : V < E := by
  by_contra! h
  have hh := phi_antitone hM hq hE hV h
  linarith


/-- Derivatives on the closed film are expressed using differentiable extensions. -/
structure Film (M q : ℝ) where
  a : ℝ → ℝ
  ap : ℝ → ℝ
  b : ℝ → ℝ
  bp : ℝ → ℝ
  da : ∀ x ∈ Icc 0 1, HasDerivAt a (ap x) x
  dap : ∀ x ∈ Icc 0 1, HasDerivAt ap (M * a x * b x) x
  db : ∀ x ∈ Icc 0 1, HasDerivAt b (bp x) x
  dbp : ∀ x ∈ Icc 0 1, HasDerivAt bp (M / q * a x * b x) x
  a0 : a 0 = 1
  bp0 : bp 0 = 0
  a1 : a 1 = 0
  b1 : b 1 = 1
  a_pos : ∀ x ∈ Ioo 0 1, 0 < a x
  b_pos : ∀ x ∈ Icc 0 1, 0 < b x

private theorem flat {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f 0 x) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)

private theorem increasing {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Icc 0 1, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Ioo 0 1, 0 < g x) : StrictMonoOn f (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact hg x (by simpa using hx)

theorem Film.interface {M q : ℝ} (S : Film M q) (hq : 0 < q) :
    q * S.b 0 = 1 + q + S.ap 0 := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t => S.ap t - q * S.bp t) 0 x := by
    intro x hx
    convert (S.dap x hx).sub ((S.dbp x hx).const_mul q) using 1
    field_simp
    ring
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : S.ap x - q * S.bp x = S.ap 0 := by
    simpa [S.bp0] using flat hd x hx
  have hlin : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t => S.a t - q * S.b t - S.ap 0 * t) 0 x := by
    intro x hx
    convert ((S.da x hx).sub ((S.db x hx).const_mul q)).sub
      ((hasDerivAt_id x).const_mul (S.ap 0)) using 1 <;> simp [Pi.sub_def, hs x hx]
  have h := flat hlin 1 (right_mem_Icc.mpr zero_le_one)
  simp [S.a0, S.a1, S.b1] at h
  linarith

/-- The two ODEs, all four boundary conditions, and positivity imply the
strict sign. No comparison or flux inequality is a hypothesis. -/
theorem Film.vkh_lt {M q V : ℝ} (S : Film M q) (hM : 0 < M) (hq : 0 < q)
    (hV : V < 1 + q) (hfix : V = Phi M q V) : V < -S.ap 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hb0 := S.b_pos 0 h0
  have hi := S.interface hq
  have hE : -S.ap 0 < 1 + q := by nlinarith [mul_pos hq hb0]
  apply strict_underestimate hM hq hE hV hfix
  have hmono : StrictMonoOn S.bp (Icc 0 1) := increasing S.dbp fun x hx =>
    mul_pos (mul_pos (div_pos hM hq) (S.a_pos x hx)) (S.b_pos x (Ioo_subset_Icc_self hx))
  have hbmono : StrictMonoOn S.b (Icc 0 1) := increasing S.db fun x hx => by
    simpa [S.bp0] using hmono h0 (Ioo_subset_Icc_self hx) hx.1
  let z := Real.sqrt (M * S.b 0)
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos hM hb0)
  have hz2 : z ^ 2 = M * S.b 0 := Real.sq_sqrt (mul_pos hM hb0).le
  let arg := fun x : ℝ => z * (1 - x)
  have darg (x : ℝ) : HasDerivAt arg (-z) x := by
    simpa [arg, id_def] using (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul z)
  let W := fun x => S.ap x * sinh (arg x) + (z * S.a x) * cosh (arg x)
  have dW (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivAt W (M * (S.b x - S.b 0) * S.a x * sinh (arg x)) x := by
    have d := ((S.dap x hx).mul ((Real.hasDerivAt_sinh (arg x)).comp x (darg x))).add
      (((S.da x hx).const_mul z).mul ((Real.hasDerivAt_cosh (arg x)).comp x (darg x)))
    convert d using 1
    · rfl
    · dsimp
      linear_combination S.a x * sinh (arg x) * hz2
  have hW : StrictMonoOn W (Icc 0 1) := increasing dW fun x hx =>
    mul_pos (mul_pos (mul_pos hM (sub_pos.mpr (hbmono h0 (Ioo_subset_Icc_self hx) hx.1)))
      (S.a_pos x hx)) (Real.sinh_pos_iff.mpr (mul_pos hz (sub_pos.mpr hx.2)))
  have cmp := hW h0 h1 zero_lt_one
  simp [W, arg, S.a0, S.a1] at cmp
  have ratio : (1 + q - -S.ap 0) / q = S.b 0 :=
    (div_eq_iff hq.ne').mpr (by linarith [mul_comm q (S.b 0)])
  simp only [Phi, ratio, ← show z = Real.sqrt (M * S.b 0) from rfl,
    ne_of_gt hz, ite_false, flux]
  apply (div_lt_iff₀ (Real.sinh_pos_iff.mpr hz)).mpr
  linarith

#print axioms Film.vkh_lt
end VKH
