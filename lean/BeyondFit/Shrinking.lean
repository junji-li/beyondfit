import BeyondFit.Joint
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem T2_shrinking (r b : ℝ) (hr : 0 < r) (hb : r < b) (s : ℕ → ℝ)
    (hs : ∀ n, 0 < s n) (ts : Tendsto s atTop (𝓝 0))
    (f v d : ℕ → Y → ℝ) (g : Y → ℝ) (hg : Measurable g)
    (hf : ∀ n, Measurable (f n)) (hv : ∀ n, Measurable (v n)) (hd : ∀ n, Measurable (d n))
    (t : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 b) ∧ Tendsto (fun n => v n y) atTop (𝓝 b) ∧
      Tendsto (fun n => d n y) atTop (𝓝 (g y))) :
    Guarantee μ r s f v d (2 * ∫ y, Phi (-|g y|) ∂μ) := by
  have hi := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ts,Eventually.of_forall hs⟩ : Tendsto s atTop (𝓝[>] 0))
  have upper : ∀ (u w : ℕ → ℝ) (a : ℝ), Tendsto u atTop (𝓝 b) → Tendsto w atTop (𝓝 a) →
      Tendsto (fun n => Phi ((u n-r)/s n+w n)) atTop (𝓝 1) := by
    intro u w a hu hw
    simp only [div_eq_mul_inv]
    exact Phi_top.comp (((hu.sub_const r).pos_mul_atTop (by linarith) hi).atTop_add hw)
  have lower : ∀ (u w : ℕ → ℝ) (b' a : ℝ), b' < 0 → Tendsto u atTop (𝓝 b') →
      Tendsto w atTop (𝓝 a) → Tendsto (fun n => Phi (u n/s n+w n)) atTop (𝓝 0) := by
    intro u w b' a h hu hw
    simp only [div_eq_mul_inv]
    exact Phi_bot.comp ((hu.neg_mul_atTop h hi).atBot_add hw)
  rw [← integral_const_mul]
  apply guarantee_of_cdf μ r _ hs f v d hf hv hd _
    (measurable_const.mul (Phi_continuous.measurable.comp ((measurable_norm.comp hg).neg : Measurable (fun y => -‖g y‖))))
    (fun _ => mul_pos (by norm_num) (Phi_pos _))
  · intro y
    obtain ⟨a,_,c⟩ := t y
    have h := (upper _ _ _ a c).sub (lower _ _ _ _ (neg_neg_of_pos hr) tendsto_const_nhds c)
    have e := h.sub (tendsto_const_nhds (x:=(1:ℝ)) |>.sub
      (((Phi_continuous.tendsto _).comp c.abs.neg).const_mul 2))
    have k := (tendsto_const_nhds (x:=(0:ℝ))).max e
    rw [show 1-0-(1-2*Phi (-|g y|)) = 2*Phi (-|g y|) by ring,
      max_eq_right (mul_nonneg (by norm_num) (Phi_pos _).le)] at k
    exact k
  · intro y
    obtain ⟨a,a',c⟩ := t y
    simp only [sub_neg_eq_add]
    exact ⟨1,upper _ _ _ a c,upper _ _ _ a' c⟩
  · intro y
    obtain ⟨a,a',c⟩ := t y
    simp only [sub_eq_add_neg]
    exact ⟨0,lower _ _ _ _ (by show -b + -r < 0;linarith) (a.neg.add_const (-r)) c.neg,
      lower _ _ _ _ (by show -b + -r < 0;linarith) (a'.neg.add_const (-r)) c.neg⟩

end BeyondFit
