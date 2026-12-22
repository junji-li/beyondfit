import BeyondFit.Location
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

theorem slice_meas (ν : Measure Z) [IsFiniteMeasure ν] {S : Set (Y × Z)}
    (hS : MeasurableSet S) : Measurable (fun y => ν.real (Prod.mk y ⁻¹' S)) :=
  (measurable_measure_prodMk_left hS).ennreal_toReal

theorem slice_prob (μ : Measure Y) (ν : Measure Z) [IsProbabilityMeasure ν]
    {S : Set (Y × Z)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, ν.real (Prod.mk y ⁻¹' S) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun _ => measureReal_nonneg))
    (slice_meas ν hS).aestronglyMeasurable,measureReal_def,Measure.prod_apply hS]
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]

theorem unit_integrable (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℝ}
    (hf : Measurable f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) : Integrable f μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' hf.aestronglyMeasurable
  exact ae_of_all μ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hb y).1]; exact (hb y).2

theorem slice_int (μ : Measure Y) [IsFiniteMeasure μ] (ν : Measure Z) [IsProbabilityMeasure ν]
    {S : Set (Y × Z)} (hS : MeasurableSet S) :
    Integrable (fun y => ν.real (Prod.mk y ⁻¹' S)) μ :=
  unit_integrable μ (slice_meas ν hS) fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩

theorem marginal_second (μ : Measure Y) [IsProbabilityMeasure μ] (ν : Measure Z)
    [IsProbabilityMeasure ν] {E : Set Z} (hE : MeasurableSet E) :
    (μ.prod ν).real (Prod.snd ⁻¹' E) = ν.real E := by
  rw [measureReal_def, ← Measure.map_apply measurable_snd hE,
      (measurePreserving_snd (μ:=μ) (ν:=ν)).map_eq]; rfl

theorem compare_normal (p q c : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (h : ∀ x ∈ S, c - (x-p)^2/2 ≤ -((x-q)^2)/2) :
    Real.exp c * (normal p).real S ≤ (normal q).real S := by
  have e : ENNReal.ofReal (Real.exp c) * normal p S ≤ normal q S := by
    rw [normal,normal,withDensity_apply',withDensity_apply',
      ← lintegral_const_mul _ (pdf_meas p)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [pdf,pdf,mul_left_comm]
    apply mul_le_mul_right
    rw [bell,bell,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h x hx]))
  have u := ENNReal.toReal_mono (measure_ne_top (normal q) S) e
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at u
  exact u

theorem compare_pair (μ : Measure Y) [IsProbabilityMeasure μ] (p q c : ℝ)
    (S : Set (Y × ℝ)) (hS : MeasurableSet S)
    (h : ∀ y ∈ S, c - (y.2-p)^2/2 ≤ -((y.2-q)^2)/2) :
    Real.exp c * (μ.prod (normal p)).real S ≤ (μ.prod (normal q)).real S := by
  rw [slice_prob μ _ hS,slice_prob μ _ hS,← integral_const_mul]
  exact integral_mono ((slice_int μ (normal p) hS).const_mul _) (slice_int μ (normal q) hS)
    (fun y => compare_normal _ _ _ _ (measurable_prodMk_left hS) (fun x hx => h (y,x) hx))

end BeyondFit
