import BeyondFit.Limits
import BeyondFit.Weak

/-! B.2, B.3. Place the coarse risks under the midpoint experiment.
Outside the limiting disputed interval no cost is imposed. -/
namespace BeyondFit
open MeasureTheory Filter Topology

noncomputable def overlapCost (t f d z : ℝ) :=
  if 0 < t ∧ t ≤ f then Real.exp (-(d^2)/2 - |d*z|) else 0

theorem overlap_bounded (t f d z : ℝ) : overlapCost t f d z ∈ Set.Icc (0:ℝ) 1 := by
  unfold overlapCost
  split
  · refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ?_⟩
    linarith [sq_nonneg d,abs_nonneg (d*z)]
  · exact ⟨le_rfl,zero_le_one⟩

theorem cost_limit {t f d : ℕ → ℝ} {a b g z : ℝ}
    (ht : Tendsto t atTop (𝓝 a)) (hf : Tendsto f atTop (𝓝 b))
    (hd : Tendsto d atTop (𝓝 g)) (ha : a ≠ 0) (hb : a ≠ b) :
    Tendsto (fun n => overlapCost (t n) (f n) (d n) z) atTop (𝓝 (overlapCost a b g z)) := by
  rcases lt_or_gt_of_ne ha with h|h
  · rw [overlapCost,if_neg (fun e => (not_lt.mpr h.le) e.1)]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually_lt_const h] with n hn
    rw [overlapCost,if_neg (fun e => (not_lt.mpr hn.le) e.1)]
  rcases lt_or_gt_of_ne hb with k|k
  · rw [overlapCost,if_pos ⟨h,k.le⟩]
    apply (overlap_limit z hd).congr'
    filter_upwards [ht.eventually_const_lt h,ht.eventually_lt hf k] with n hn kn
    rw [overlapCost,if_pos ⟨hn,kn.le⟩]
  · rw [overlapCost,if_neg (fun e => (not_le.mpr k) e.2)]
    apply tendsto_const_nhds.congr'
    filter_upwards [hf.eventually_lt ht k] with n hn
    rw [overlapCost,if_neg (fun e => (not_le.mpr hn) e.2)]

variable {Y : Type} [MeasurableSpace Y]

theorem asymptotic_coarse (μ : Measure Y) [IsProbabilityMeasure μ]
    (t f d : ℕ → Y → ℝ) (a g z : Y → ℝ) (b : ℝ)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun n => t n y) atTop (𝓝 (a y)))
    (hf : ∀ᵐ y ∂μ, Tendsto (fun n => f n y) atTop (𝓝 b))
    (hd : ∀ᵐ y ∂μ, Tendsto (fun n => d n y) atTop (𝓝 (g y)))
    (h : ∀ᵐ y ∂μ, a y ≠ 0 ∧ a y ≠ b)
    (hm : ∀ n, Measurable (fun y => overlapCost (t n y) (f n y) (d n y) (z y)))
    (he : Measurable (fun y => overlapCost (a y) b (g y) (z y))) :
    Tendsto (fun n => ∫ y, overlapCost (t n y) (f n y) (d n y) (z y) ∂μ) atTop
      (𝓝 (∫ y, overlapCost (a y) b (g y) (z y) ∂μ)) := by
  refine bounded_mean μ _ _ hm (fun _ _ => overlap_bounded _ _ _ _) he
    (fun _ => overlap_bounded _ _ _ _) ?_
  filter_upwards [ht,hf,hd,h] with y t' f' d' h'
  exact cost_limit t' f' d' h'.1 h'.2

theorem fixed_innovation (μ : Measure Y) [IsProbabilityMeasure μ] (a z : Y → ℝ) (b : ℝ)
    (hm : MeasurableSet {y | 0 < a y ∧ a y ≤ b}) :
    (∫ y, overlapCost (a y) b 0 (z y) ∂μ) = μ.real {y | 0 < a y ∧ a y ≤ b} := by
  let A := {y | 0 < a y ∧ a y ≤ b}
  have e : (fun y => overlapCost (a y) b 0 (z y)) = A.indicator (fun _ => (1:ℝ)) := by
    ext y
    simp [overlapCost,A,Set.indicator]
  rw [e,integral_eq_lintegral_of_nonneg_ae]
  · have h : (fun y => ENNReal.ofReal (A.indicator (fun _ => (1:ℝ)) y)) =
        A.indicator (fun _ => (1:ENNReal)) := by
      ext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [h,lintegral_indicator_const hm,one_mul]; rfl
  · apply ae_of_all
    intro y
    by_cases hy : y ∈ A <;> simp [hy]
  · exact (measurable_const.indicator hm).aestronglyMeasurable

theorem signed_zero (μ : Measure Y) [IsProbabilityMeasure μ]
    (b v t loss : ℕ → Y → ℝ) (c a : Y → ℝ)
    (hb : ∀ᵐ y ∂μ, Tendsto (fun n => b n y) atTop (𝓝 (c y)))
    (hv : ∀ᵐ y ∂μ, Tendsto (fun n => v n y) atTop (𝓝 (c y)))
    (ht : ∀ᵐ y ∂μ, Tendsto (fun n => t n y) atTop (𝓝 (a y)))
    (h : ∀ᵐ y ∂μ, a y ≠ c y) (hm : ∀ n, Measurable (loss n))
    (hl : ∀ n y, loss n y ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ n y, (b n y < t n y ↔ v n y < t n y) → loss n y = 0) :
    Tendsto (fun n => ∫ y, loss n y ∂μ) atTop (𝓝 0) := by
  have g := bounded_mean μ loss (fun _ => 0) hm hl measurable_const
    (fun _ => ⟨le_rfl,zero_le_one⟩)
  rw [integral_zero] at g
  apply g
  filter_upwards [hb,hv,ht,h] with y b' v' t' h'
  apply tendsto_const_nhds.congr'
  filter_upwards [signed_eventually b' v' t' h'] with n hn
  exact (he n y hn).symm

theorem eventually_strict (O S R : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ho : Tendsto O atTop (𝓝 c)) (hs : Tendsto S atTop (𝓝 0))
    (hr : ∀ n, O n / 2 ≤ R n) : ∀ᶠ n in atTop, S n < R n := by
  filter_upwards [hs.eventually_lt (ho.div_const 2) (half_pos hc)] with n hn
  exact hn.trans_le (hr n)

end BeyondFit
