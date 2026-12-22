import BeyondFit.Tilt
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal

noncomputable abbrev std := normal 0
noncomputable abbrev gauss₂ := std.prod std

noncomputable def shear (t : ℝ) (p : ℝ × ℝ) := (p.1,p.2+t*p.1)
noncomputable def turn (a b : ℝ) (p : ℝ × ℝ) := (a*p.1-b*p.2,b*p.1+a*p.2)

theorem shear_preserves (t : ℝ) : MeasurePreserving (shear t) (dx.prod dx) (dx.prod dx) := by
  have m : Measurable (shear t) := by unfold shear;fun_prop
  refine ⟨m,?_⟩
  ext S hS
  rw [Measure.map_apply m hS,Measure.prod_apply (hS.preimage m),Measure.prod_apply hS]
  apply lintegral_congr
  intro x
  exact (dx_add (t*x)).measure_preimage (hS.preimage measurable_prodMk_left).nullMeasurableSet

theorem turn_dx (a b : ℝ) (h : a^2+b^2=1) (ha : a ≠ -1) :
    MeasurePreserving (turn a b) (dx.prod dx) (dx.prod dx) := by
  have k : 1+a ≠ 0 := by intro e;apply ha;linarith
  have v := shear_preserves (b/(1+a))
  have w := Measure.measurePreserving_swap (μ:=dx) (ν:=dx)
  have g := v.comp (w.comp ((shear_preserves (-b)).comp (w.comp v)))
  refine g.congr (by unfold turn;fun_prop) (ae_of_all _ ?_)
  intro p
  simp only [Function.comp_apply,shear,Prod.swap_prod_mk,turn,Prod.mk.injEq]
  constructor
  · field_simp;linear_combination -p.1 * h
  · field_simp;linear_combination -(b*p.1+(1+a)*p.2)*h

theorem preserve_weight {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {T : Y → Y} (ht : MeasurePreserving T μ μ) {f : Y → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ x, f (T x) = f x) : MeasurePreserving T (μ.withDensity f) (μ.withDensity f) := by
  refine ⟨ht.measurable,?_⟩
  ext S hs
  rw [Measure.map_apply ht.measurable hs,withDensity_apply _ hs,← lintegral_indicator hs,
    ← ht.lintegral_comp (hf.indicator hs),withDensity_apply _ (hs.preimage ht.measurable),
    ← lintegral_indicator (hs.preimage ht.measurable)]
  apply lintegral_congr
  intro x
  by_cases e : T x ∈ S <;> simp [indicator,e,h]

theorem turn_normal (a b : ℝ) (h : a^2+b^2=1) (ha : a ≠ -1) :
    MeasurePreserving (turn a b) gauss₂ gauss₂ := by
  have m : Measurable (fun x : ℝ × ℝ => pdf 0 x.2) := (pdf_meas _).comp measurable_snd
  have n : Measurable (fun x : ℝ × ℝ => pdf 0 x.1) := (pdf_meas _).comp measurable_fst
  have : IsProbabilityMeasure (dx.withDensity (pdf 0)) := normal_prob 0
  unfold gauss₂ std normal
  rw [density_left dx _ (pdf_meas 0),density_right dx dx (pdf_meas 0),← withDensity_mul _ m n]
  apply preserve_weight (turn_dx a b h ha) (m.mul n)
  intro p
  simp only [Pi.mul_apply,turn,pdf,sub_zero,bell]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (normZ⁻¹) _ (normZ⁻¹),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add]
  congr 3
  linear_combination -(p.1^2+p.2^2)/2*h

end BeyondFit
