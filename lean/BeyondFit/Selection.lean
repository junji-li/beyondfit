import BeyondFit.General
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

noncomputable def tvBound (m n : Y → ℝ) := ∫ y, 1-2*Phi (-|m y-n y|/2) ∂μ

theorem tv_dominates {m n : Y → ℝ} (hm : Measurable m) (hn : Measurable n)
    {A : Set (Y × ℝ)} (ha : MeasurableSet A) :
    |chance μ m A - chance μ n A| ≤ tvBound μ m n := by
  obtain ⟨p,i⟩ := chance_equation μ hm ha
  obtain ⟨q,j⟩ := chance_equation μ hn ha
  have t : Integrable (fun y => 1-2*Phi (-|m y-n y|/2)) μ := by
    apply unit_integrable μ (by have := Phi_continuous.measurable;fun_prop)
    intro y
    have e := Phi_mono (show -|m y-n y|/2 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))
    rw [Phi_zero] at e
    exact ⟨by linarith,by linarith [(Phi_unit (-|m y-n y|/2)).1]⟩
  rw [p,q,abs_sub_le_iff,← integral_sub i j,← integral_sub j i]
  constructor
  · exact integral_mono (i.sub j) t (fun y => variation _ _ _ (ha.preimage measurable_prodMk_left))
  · exact integral_mono (j.sub i) t (fun y => by
      rw [abs_sub_comm (m y)]
      exact variation _ _ _ (ha.preimage measurable_prodMk_left))

theorem tv_zero (m n : ℕ → Y → ℝ) (hm : ∀ i, Measurable (m i)) (hn : ∀ i, Measurable (n i))
    (h : ∀ y, Tendsto (fun i => m i y - n i y) atTop (𝓝 0)) :
    Tendsto (fun i => tvBound μ (m i) (n i)) atTop (𝓝 0) := by
  let F := fun i y => 1-2*Phi (-|m i y-n i y|/2)
  have mf : ∀ i, Measurable (F i) := by intro i;have := Phi_continuous.measurable;unfold F;fun_prop
  have bf : ∀ i y, F i y ∈ Icc (0:ℝ) 1 := by
    intro i y
    have e := Phi_mono (show -|m i y-n i y|/2 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))
    rw [Phi_zero] at e
    unfold F
    exact ⟨by linarith,by linarith [(Phi_unit (-|m i y-n i y|/2)).1]⟩
  have k := bounded_mean μ F (fun _ => 0) mf bf measurable_const (fun _ => ⟨le_rfl,zero_le_one⟩)
    (ae_of_all μ (by
      intro y
      have g := (tendsto_const_nhds (x:=(1:ℝ))).sub
        (((Phi_continuous.tendsto _).comp ((h y).abs.neg.div_const 2)).const_mul 2)
      norm_num only [abs_zero,neg_zero,zero_div,Phi_zero] at g
      exact g))
  rw [integral_zero] at k
  exact k

theorem chance_limit (m : ℕ → Y → ℝ) (hm : ∀ i, Measurable (m i))
    (h : ∀ y, Tendsto (fun i => m i y) atTop (𝓝 0)) {A : Set (Y × ℝ)}
    (ha : MeasurableSet A) :
    Tendsto (fun i => chance μ (m i) A) atTop (𝓝 (chance μ 0 A)) := by
  have e := tv_zero μ m (fun _ => 0) hm (fun _ => measurable_const)
    (fun y => by simpa only [Pi.zero_apply,sub_zero] using h y)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun i => norm_nonneg _) (fun i => tv_dominates μ (hm i) measurable_const ha)

theorem T2_G (m n : ℕ → Y → ℝ) (hm : ∀ i, Measurable (m i)) (hn : ∀ i, Measurable (n i))
    (h : ∀ y, Tendsto (fun i => m i y) atTop (𝓝 0))
    (k : ∀ y, Tendsto (fun i => n i y) atTop (𝓝 0))
    {J : Set (Y × ℝ)} (hj : MeasurableSet J) (p : 0 < chance μ 0 J) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ A : Set (Y × ℝ), MeasurableSet A →
      |chance μ (m i) (A ∩ J)/chance μ (m i) J -
        chance μ (n i) (A ∩ J)/chance μ (n i) J| < ε := by
  intro ε he
  have a := chance_limit μ m hm h hj
  have b := chance_limit μ n hn k hj
  have d := tv_zero μ m n hm hn (fun y => by simpa using (h y).sub (k y))
  have t := d.const_mul 2
  rw [mul_zero] at t
  have g := selected_limit t a p
  filter_upwards [a.eventually_const_lt p,b.eventually_const_lt p,g.eventually_lt_const he]
    with i ai bi gi
  intro A ha
  exact lt_of_le_of_lt (conditional_tv _ _ _ _ _ ai bi measureReal_nonneg
    (measureReal_mono (preimage_mono inter_subset_right))
    (tv_dominates μ (hm i) (hn i) (ha.inter hj)) (tv_dominates μ (hm i) (hn i) hj)) gi

end BeyondFit
