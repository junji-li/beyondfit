import BeyondFit.Variation
import BeyondFit.Innovation
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]

theorem density_right (μ : Measure Y) (ν : Measure W) [SFinite ν]
    {f : W → ℝ≥0∞} (hf : Measurable f) [SFinite (ν.withDensity f)] :
    μ.prod (ν.withDensity f) = (μ.prod ν).withDensity (fun x => f x.2) := by
  ext S hS
  rw [Measure.prod_apply hS,withDensity_apply _ hS,← lintegral_indicator hS,
      lintegral_prod (S.indicator (fun x => f x.2)) ((hf.comp measurable_snd).indicator hS).aemeasurable]
  apply lintegral_congr
  intro y
  rw [withDensity_apply _ (hS.preimage measurable_prodMk_left),
      ← lintegral_indicator (hS.preimage measurable_prodMk_left)]
  apply lintegral_congr
  intro z
  by_cases h : (y,z) ∈ S <;> simp [Set.indicator,h]

theorem density_left (μ : Measure Y) (ν : Measure W) [SFinite ν]
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).prod ν = (μ.prod ν).withDensity (fun x => f x.1) := by
  ext S hS
  rw [Measure.prod_apply hS,lintegral_withDensity_eq_lintegral_mul μ hf
      (measurable_measure_prodMk_left hS),withDensity_apply _ hS,← lintegral_indicator hS,
      lintegral_prod (S.indicator (fun x => f x.1)) ((hf.comp measurable_fst).indicator hS).aemeasurable]
  apply lintegral_congr
  intro y
  rw [Pi.mul_apply, ← lintegral_indicator_const (hS.preimage measurable_prodMk_left)]
  apply lintegral_congr
  intro z
  by_cases h : (y,z) ∈ S <;> simp [Set.indicator,h]

noncomputable def tilt (m z : ℝ) :=
  Real.exp (-((z-m)^2)/2) / Real.exp (-(z^2)/2)

theorem tilt_meas (m : ℝ) : Measurable (tilt m) := by unfold tilt;fun_prop

theorem tilt_pos (m z : ℝ) : 0 < tilt m z := by unfold tilt; positivity

theorem normal_tilt (m : ℝ) :
    normal m = (normal 0).withDensity (fun z => ENNReal.ofReal (tilt m z)) := by
  rw [normal,normal,← withDensity_mul dx (pdf_meas _) (tilt_meas _).ennreal_ofReal]
  congr 1
  ext z
  rw [Pi.mul_apply,pdf,pdf,bell,bell,sub_zero,mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,tilt,mul_div_cancel₀ _ (Real.exp_pos _).ne']

noncomputable def world (μ : Measure Y) (m : ℝ) := (μ.prod (normal m)).prod (normal 0)

theorem world_tilt (μ : Measure Y) (m : ℝ) :
    world μ m = (world μ 0).withDensity (fun p => ENNReal.ofReal (tilt m p.1.2)) := by
  have : IsProbabilityMeasure ((normal 0).withDensity (fun z => ENNReal.ofReal (tilt m z))) := by
    rw [← normal_tilt];infer_instance
  unfold world
  rw [normal_tilt m,density_right μ _ (tilt_meas m).ennreal_ofReal]
  have h : Measurable (fun p : Y × ℝ => ENNReal.ofReal (tilt m p.2)) :=
    (tilt_meas m).ennreal_ofReal.comp measurable_snd
  rw [density_left (μ.prod (normal 0)) (normal 0) h]

theorem weight_slice (μ : Measure Y) (ν : Measure W) [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) (hp : ∀ y, 0 ≤ f y)
    {S : Set (Y × W)} (hS : MeasurableSet S) :
    ((μ.prod ν).withDensity (fun p => ENNReal.ofReal (f p.1))).real S =
    ∫ y, f y * ν.real (Prod.mk y ⁻¹' S) ∂μ := by
  rw [← density_left _ _ hf.ennreal_ofReal,measureReal_def,Measure.prod_apply hS,
    lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (measurable_measure_prodMk_left hS),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun y => mul_nonneg (hp y) measureReal_nonneg))
      (hf.mul (slice_meas ν hS)).aestronglyMeasurable]
  simp only [Pi.mul_apply,ENNReal.ofReal_mul (hp _),measureReal_def, ENNReal.ofReal_toReal
    (measure_ne_top ν _)]

end BeyondFit
