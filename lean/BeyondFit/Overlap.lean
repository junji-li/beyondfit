import BeyondFit.Midpoint
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem world_prob (m : ℝ) : IsProbabilityMeasure (world μ m) := by unfold world;infer_instance
attribute [instance] world_prob

theorem split_inf {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (A : Set Ω) (ha : MeasurableSet A)
    (lo : ∀ x ∈ A, f x ≤ g x) (hi : ∀ x ∈ Aᶜ, g x ≤ f x) :
    (ν.withDensity (fun x => ENNReal.ofReal (f x)) ⊓
      ν.withDensity (fun x => ENNReal.ofReal (g x))) univ =
      ν.withDensity (fun x => ENNReal.ofReal (f x)) A +
      ν.withDensity (fun x => ENNReal.ofReal (g x)) Aᶜ := by
  rw [minimum_measure ν hf hg,← measure_add_measure_compl ha,
      withDensity_apply _ ha,withDensity_apply _ ha.compl,
      withDensity_apply _ ha,withDensity_apply _ ha.compl]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ha] with x hx
    rw [min_eq_left (lo x hx)]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ha.compl] with x hx
    rw [min_eq_right (hi x hx)]

theorem full_overlap (κ : ℝ) (hk : 0 ≤ κ) :
    (world μ (-(κ/2)) ⊓ world μ (κ/2)).real univ = 2 * Phi (-κ/2) := by
  let A : Set ((Y × ℝ) × ℝ) := Prod.fst ⁻¹' rightCut 0
  have ha : MeasurableSet A := (right_ms _).preimage measurable_fst
  have h : ∀ m, Measurable (fun p : (Y × ℝ) × ℝ => tilt m p.1.2) :=
    fun m => (tilt_meas m).comp (measurable_snd.comp measurable_fst)
  have e := split_inf (world μ 0) _ _ (h (-(κ/2))) (h (κ/2)) A ha
    (by intro x hx;change 0 ≤ x.1.2 at hx;unfold tilt
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le)
    (by intro x hx;change ¬0 ≤ x.1.2 at hx;unfold tilt
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le)
  rw [← world_tilt,← world_tilt] at e
  have p : ∀ m, (world μ m).real A = Phi m := by
    intro m
    have v := measurePreserving_fst (μ:=μ.prod (normal m)) (ν:=normal 0)
    exact (v.measureReal_preimage (right_ms 0).nullMeasurableSet).trans
      ((right_prob μ m 0).trans (by rw [sub_zero]))
  rw [measureReal_def,e,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change (world μ (-(κ/2))).real A + (world μ (κ/2)).real Aᶜ = _
  rw [probReal_compl_eq_one_sub ha,p,p,neg_div,Phi_symm];ring

theorem tilt_mean (κ : ℝ) (hk : 0 ≤ κ) :
    (∫ y, weight κ y.2 ∂(μ.prod (normal 0))) = 2*Phi (-κ/2) := by
  have e := full_overlap μ κ hk
  have m : Measurable (fun p : Y × ℝ => weight κ p.2) := by unfold weight;fun_prop
  rw [midpoint_measure μ κ hk,world,weight_slice _ _ m
      (by intro y;unfold weight;positivity) MeasurableSet.univ] at e
  simpa using e

end BeyondFit
