import BeyondFit.Intervals
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem L2 (κ : ℝ) (hk : 0 ≤ κ) (A : Set (Y × ℝ)) (ha : MeasurableSet A) :
    let P := experiment μ 0
    let Q := experiment μ κ
    2*Phi (-κ/2) ≤ P.real A + Q.real Aᶜ ∧
      Phi (-κ/2) ≤ max (P.real A) (Q.real Aᶜ) ∧
      P.real (rightCut (κ/2)) = Phi (-κ/2) ∧ Q.real (rightCut (κ/2))ᶜ = Phi (-κ/2) := by
  intro P Q
  have lo : 2*Phi (-κ/2) ≤ P.real A + Q.real Aᶜ := by
    have e : (∫ y, (normal κ).real (Prod.mk y ⁻¹' A) - (normal 0).real (Prod.mk y ⁻¹' A) ∂μ) ≤
        ∫ _ : Y, 1-2*Phi (-κ/2) ∂μ := by
      apply integral_mono ((slice_int μ (normal κ) ha).sub (slice_int μ (normal 0) ha))
        (integrable_const _)
      intro y
      have z := variation κ 0 (Prod.mk y ⁻¹' A) (ha.preimage measurable_prodMk_left)
      rw [sub_zero,abs_of_nonneg hk] at z
      exact z
    rw [integral_sub (slice_int μ (normal κ) ha) (slice_int μ (normal 0) ha),
      integral_const,probReal_univ,one_smul] at e
    rw [probReal_compl_eq_one_sub ha]
    unfold P Q experiment
    rw [slice_prob _ _ ha,slice_prob _ _ ha]
    linarith
  refine ⟨lo,by linarith [le_max_left (P.real A) (Q.real Aᶜ),le_max_right (P.real A) (Q.real Aᶜ)],
    ?_,?_⟩
  · unfold P;rw [right_prob,zero_sub,neg_div]
  · unfold Q;rw [probReal_compl_eq_one_sub (right_ms _),right_prob,show κ-κ/2=κ/2 by ring,
      neg_div,Phi_symm]

theorem L3 (κ d : ℝ) (hk : 0 ≤ κ) {b c x : Y × ℝ → ℝ}
    (hb : Measurable b) (hc : Measurable c) (hx : Measurable x) (gap : ∀ y, d ≤ c y-b y) :
    Phi (-κ/2) ≤ max ((experiment μ 0).real {y | d/2 ≤ |x y-b y|})
      ((experiment μ κ).real {y | d/2 ≤ |x y-c y|}) := by
  let A := {y | |x y-c y| < |x y-b y|}
  have ha : MeasurableSet A := measurableSet_lt (continuous_abs.measurable.comp (hx.sub hc))
    (continuous_abs.measurable.comp (hx.sub hb))
  apply (L2 μ κ hk A ha).2.1.trans
  apply max_le_max
  · refine measureReal_mono ?_
    intro y hy
    exact le_of_not_gt fun h => (not_lt.mpr ((nearest _ _ _ _ (gap y)).1 h).le) hy
  · refine measureReal_mono ?_
    intro y hy
    exact le_of_not_gt fun h => hy ((nearest _ _ _ _ (gap y)).2 h)

theorem quantile_exists (α : ℝ) (h : 0 < α) (k : α < 1) : ∃ z, Phi z = 1-α := by
  obtain ⟨x,hx⟩ := (Phi_bot.eventually_lt_const (show 0 < 1-α by linarith)).exists
  obtain ⟨y,hy⟩ := (Phi_top.eventually_const_lt (show 1-α < 1 by linarith)).exists
  have e : x ≤ y := le_of_not_gt fun r => not_lt.mpr (Phi_mono r.le) (hx.trans hy)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc e Phi_continuous.continuousOn ⟨hx.le,hy.le⟩
  exact ⟨z,hz⟩

end BeyondFit
