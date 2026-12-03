import UpperBound

noncomputable section

namespace LDF

open Real

/-- At this time all the modal exponentials are integer powers of y. -/
private def timeAt (b : ℕ) (y : ℝ) := -(b : ℝ) * log y / π^2

private def prefixMass {K : Type*} [Field K] (b m : ℕ) (y : K) : K :=
  ∑ n ∈ Finset.range m, y^(b * n^2) / (n : K)^2

private theorem cast_prefix (b m : ℕ) (q : ℚ) :
    ((prefixMass b m q : ℚ) : ℝ) = prefixMass b m (q : ℝ) := by
  unfold prefixMass
  push_cast
  rfl

private theorem time_pos {b : ℕ} (hb : 0 < b) {y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    0 < timeAt b y := by
  unfold timeAt
  apply div_pos _ (by positivity)
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by exact_mod_cast hb)) (log_neg hy hy')

private theorem mode_at (b n : ℕ) {y : ℝ} (hy : 0 < y) :
    mode (timeAt b y) n = y^(b * n^2) / (n : ℝ)^2 := by
  have he : exp (-((n : ℝ)^2) * (π^2 * timeAt b y)) = y^(b * n^2) := by
    calc
      _ = exp (log y * ((b * n^2 : ℕ) : ℝ)) := by
        congr 1
        unfold timeAt
        push_cast
        field_simp
      _ = _ := by rw [exp_mul_natCast, exp_log hy]
  rw [mode, he]
  ring

private theorem exp_at (a b : ℕ) (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    exp (-((a : ℝ) / b * π^2) * timeAt b y) = y^a := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  calc
    _ = exp (log y * (a : ℝ)) := by
      congr 1
      unfold timeAt
      field_simp
    _ = _ := by rw [exp_mul_natCast, exp_log hy]

private theorem weight_bounds : (6079 / 10000 : ℝ) ≤ 6 / π^2 ∧
    6 / π^2 ≤ 60793 / 100000 := by
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    have h := pow_lt_pow_left₀ pi_lt_d4 pi_nonneg (n := 2) (by decide)
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    have h := pow_lt_pow_left₀ pi_gt_d6 (by norm_num) (n := 2) (by decide)
    linarith

private theorem survival_at_bounds {b : ℕ} (hb : 0 < b) (m : ℕ) {y : ℝ}
    (hy : 0 < y) (hy' : y < 1) :
    6079 / 10000 * prefixMass b m y ≤ survival (timeAt b y) ∧
    survival (timeAt b y) ≤ 60793 / 100000 * prefixMass b m y + y^(b*m^2) := by
  let t := timeAt b y
  have hs := mode_summable (time_pos hb hy hy').le
  have hpre : prefixMass b m y = ∑ n ∈ Finset.range m, mode t n := by
    simp only [prefixMass, t, mode_at b _ hy]
  have hp : 0 ≤ prefixMass b m y := by
    rw [hpre]
    exact Finset.sum_nonneg (fun n _ => mode_nonneg t n)
  have hz := hasSum_zeta_two
  have split := hz.summable.sum_add_tsum_nat_add m
  rw [hz.tsum_eq] at split
  have htail : (∑' n : ℕ, 1 / ((n + m : ℕ) : ℝ)^2) ≤ π^2 / 6 := by
    linarith [show 0 ≤ ∑ n ∈ Finset.range m, (1 : ℝ) / (n : ℝ)^2 from
      Finset.sum_nonneg (fun n _ => by positivity)]
  have hscaled := ((summable_nat_add_iff m).mpr hz.summable).mul_right (y^(b*m^2))
  have htailmode : (∑' n : ℕ, mode t (n+m)) ≤
      (π^2 / 6) * y^(b*m^2) := by
    calc
      _ ≤ ∑' n : ℕ, (1 / ((n+m : ℕ) : ℝ)^2) * y^(b*m^2) := by
        apply ((summable_nat_add_iff m).mpr hs).tsum_le_tsum _ hscaled
        intro n
        rw [mode_at b _ hy]
        have hle : b * m^2 ≤ b * (n+m)^2 := by gcongr; omega
        have := pow_le_pow_of_le_one hy.le hy'.le hle
        simpa only [one_div, div_eq_inv_mul, mul_one] using
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (sq_nonneg (((n+m : ℕ) : ℝ))))
      _ = (∑' n : ℕ, 1 / ((n+m : ℕ) : ℝ)^2) * y^(b*m^2) := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_right htail (by positivity)
  have hw : 0 ≤ 6 / π^2 := by positivity
  constructor
  · unfold survival
    apply mul_le_mul weight_bounds.1 _ hp hw
    rw [hpre]
    exact hs.sum_le_tsum _ (fun n _ => mode_nonneg t n)
  · unfold survival
    rw [← hs.sum_add_tsum_nat_add m, ← hpre, mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right weight_bounds.2 hp)
    calc
      _ ≤ (6 / π^2) * ((π^2 / 6) * y^(b*m^2)) := mul_le_mul_of_nonneg_left htailmode hw
      _ = _ := by field_simp

private theorem error_le_E {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    |F t - G k t| ≤ E k := by
  unfold E
  refine le_csSup ?_ (Set.mem_image_of_mem _ ht)
  refine ⟨1, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hf := F_mem_Ioo hs
  have hex : exp (-k*s) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (le_of_lt hs))
  change |F s - G k s| ≤ 1
  rw [G, abs_le]
  exact ⟨by linarith [hf.1, exp_pos (-k*s)], by linarith [hf.2]⟩

private theorem positive_witness (a b m : ℕ) (hb : 0 < b) (q δ : ℚ)
    (hq : 0 < q) (hq' : q < 1)
    (certificate : δ < q^a - 60793 / 100000 * prefixMass b m q - q^(b*m^2))
    {k : ℝ} (hk : 0 < k) (hcut : k ≤ (a : ℝ)/b * π^2) : (δ : ℝ) < E k := by
  have hy : 0 < (q : ℝ) := by exact_mod_cast hq
  have hy' : (q : ℝ) < 1 := by exact_mod_cast hq'
  let t := timeAt b (q : ℝ)
  have ht : 0 < t := time_pos hb hy hy'
  have hc := (Rat.cast_lt (K := ℝ)).mpr certificate
  push_cast [cast_prefix] at hc
  have hs := (survival_at_bounds hb m hy hy').2
  have hg : (q : ℝ)^a ≤ exp (-k * t) := by
    rw [← exp_at a b hb hy]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcut) ht.le)
  have h : (δ : ℝ) < F t - G k t := by
    unfold F G
    dsimp only [t] at *
    linarith
  exact h.trans_le ((le_abs_self _).trans (error_le_E hk ht))

private theorem negative_witness (a b m : ℕ) (hb : 0 < b) (q δ : ℚ)
    (hq : 0 < q) (hq' : q < 1)
    (certificate : δ < 6079 / 10000 * prefixMass b m q - q^a)
    {k : ℝ} (hk : 0 < k) (hcut : (a : ℝ)/b * π^2 ≤ k) : (δ : ℝ) < E k := by
  have hy : 0 < (q : ℝ) := by exact_mod_cast hq
  have hy' : (q : ℝ) < 1 := by exact_mod_cast hq'
  let t := timeAt b (q : ℝ)
  have ht : 0 < t := time_pos hb hy hy'
  have hc := (Rat.cast_lt (K := ℝ)).mpr certificate
  push_cast [cast_prefix] at hc
  have hs := (survival_at_bounds hb m hy hy').1
  have hg : exp (-k * t) ≤ (q : ℝ)^a := by
    rw [← exp_at a b hb hy]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcut) ht.le)
  have h : (δ : ℝ) < -(F t - G k t) := by
    unfold F G
    dsimp only [t] at *
    linarith
  exact h.trans_le ((neg_le_abs _).trans (error_le_E hk ht))

set_option maxHeartbeats 0 in
theorem E15_gt : 17/100 < E 15 := by
  have cut : (15 : ℝ) ≤ 38/25 * π^2 := by
    have h := pow_lt_pow_left₀ pi_gt_d6 (by norm_num) (n := 2) (by decide)
    linarith
  have h := positive_witness 38 25 10 (by decide) (9953/10000) (17/100)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) cut
  push_cast at h
  exact h

set_option maxHeartbeats 0 in
/-- One positive time works for rates on each side of the cut 121 π² / 54. -/
theorem universal_lower {k : ℝ} (hk : 0 < k) : 12/100 < E k := by
  rcases le_total k (121/54 * π^2) with h | h
  · have H := positive_witness 121 54 15 (by decide) (99897/100000) (12/100)
      (by norm_num) (by norm_num) (by decide +kernel) hk h
    push_cast at H
    exact H
  · have H := negative_witness 121 54 6 (by decide) (9814/10000) (12/100)
      (by norm_num) (by norm_num) (by decide +kernel) hk h
    push_cast at H
    exact H

theorem competitor_beats_15 : E competitor < E 15 :=
  E_competitor_le.trans_lt (lt_trans (by norm_num : (169 : ℝ)/1000 < 17/100) E15_gt)

theorem fifteen_not_minimal : ∃ k : ℝ, 0 < k ∧ E k < E 15 :=
  ⟨competitor, competitor_pos, competitor_beats_15⟩

theorem best_beats_15 {k : ℝ} (hmin : ∀ j : ℝ, 0 < j → E k ≤ E j) :
    E k < E 15 :=
  (hmin competitor competitor_pos).trans_lt competitor_beats_15

#print axioms E15_gt
#print axioms universal_lower
#print axioms fifteen_not_minimal
#print axioms best_beats_15

end LDF
