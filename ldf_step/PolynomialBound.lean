import Mathlib.Tactic

namespace LDF

/-- First six nonzero modes with a rational lower bound on their normalization. -/
def partialMass {K : Type*} [Field K] (x : K) : K :=
  (6079 / 10000 : K) * ∑ n ∈ Finset.range 7, x^(27 * n^2) / (n : K)^2

private theorem partialMass_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    partialMass x ≤ partialMass y := by
  unfold partialMass
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro n _
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (sq_nonneg _)

private theorem cast_partialMass (q : ℚ) : ((partialMass q : ℚ) : ℝ) = partialMass (q : ℝ) := by
  unfold partialMass
  push_cast
  rfl

private def safe (l r : ℚ) : Bool :=
  decide (r^41 - partialMass l ≤ 17039 / 100000 ∧
    r^42 - partialMass l ≤ 169 / 1000 ∧ r^27 - l^42 ≤ 169 / 1000)

/-- Each accepted interval bounds both signed errors over the entire closed interval. -/
private theorem safe_sound {l r : ℚ} (h : safe l r = true) (hl : 0 ≤ l)
    {x : ℝ} (ha : (l : ℝ) ≤ x) (hb : x ≤ (r : ℝ)) :
    x^41 - partialMass x ≤ 17039 / 100000 ∧
      x^42 - partialMass x ≤ 169 / 1000 ∧ x^27 - x^42 ≤ 169 / 1000 := by
  have ⟨hp, hc, hn⟩ := of_decide_eq_true h
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  have hn' := (Rat.cast_le (K := ℝ)).mpr hn
  push_cast [cast_partialMass] at hp' hc' hn'
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  exact ⟨(sub_le_sub (pow_le_pow_left₀ (hl'.trans ha) hb 41) (partialMass_mono hl' ha)).trans hp',
    (sub_le_sub (pow_le_pow_left₀ (hl'.trans ha) hb 42) (partialMass_mono hl' ha)).trans hc',
    (sub_le_sub (pow_le_pow_left₀ (hl'.trans ha) hb 27) (pow_le_pow_left₀ hl' ha 42)).trans hn'⟩

private def cover : ℕ → ℚ → ℚ → Bool
  | 0, l, r => safe l r
  | depth + 1, l, r =>
    safe l r || (cover depth l ((l+r)/2) && cover depth ((l+r)/2) r)

private theorem cover_sound (d : ℕ) {l r : ℚ} (h : cover d l r = true)
    (hl : 0 ≤ l) {x : ℝ} (ha : (l : ℝ) ≤ x) (hb : x ≤ (r : ℝ)) :
    x^41 - partialMass x ≤ 17039 / 100000 ∧
      x^42 - partialMass x ≤ 169 / 1000 ∧ x^27 - x^42 ≤ 169 / 1000 := by
  induction d generalizing l r with
  | zero => exact safe_sound h hl ha hb
  | succ d ih =>
    simp only [cover, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact safe_sound h hl ha hb
    · rcases le_total x (((l+r)/2 : ℚ) : ℝ) with hmid | hmid
      · exact ih h₁ hl ha hmid
      · have hlr : l ≤ r := by exact_mod_cast ha.trans hb
        exact ih h₂ (by linarith) hmid hb

set_option maxHeartbeats 0 in
private theorem unit_covered : cover 20 0 1 = true := by decide +kernel

theorem polynomial_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x^41 - partialMass x ≤ 17039 / 100000 ∧
      x^42 - partialMass x ≤ 169 / 1000 ∧ x^27 - x^42 ≤ 169 / 1000 := by
  apply cover_sound 20 unit_covered (by norm_num)
  · simpa using hx
  · simpa using hx'

end LDF
