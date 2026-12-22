import BeyondFit.Plane
import BeyondFit.Midpoint
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]

/-- The scalar base case and binary join below generate products of
independent unit-variance cells in an arbitrary normalized direction. -/
structure Block (Y : Type) [MeasurableSpace Y] where
  law : ℝ → Measure Y
  coord : Y → ℝ
  prob : ∀ t, IsProbabilityMeasure (law t)
  proj : MeasurePreserving coord (law 0) std
  shift : ∀ t, law t = (law 0).withDensity (fun y => ENNReal.ofReal (tilt t (coord y)))

attribute [instance] Block.prob

noncomputable def oneCell : Block ℝ where
  law := normal
  coord := id
  prob := normal_prob
  proj := MeasurePreserving.id _
  shift := normal_tilt

theorem combine_normal (a b : ℝ) (h : a^2+b^2=1) :
    MeasurePreserving (fun p : ℝ × ℝ => a*p.1+b*p.2) gauss₂ std := by
  by_cases e : a = -1
  · have k : b = 0 := by nlinarith
    have r : MeasurePreserving (fun z : ℝ => -z) std std := by
      simpa only [zero_sub] using reverse_normal 0
    simpa only [e,k,neg_one_mul,zero_mul,add_zero,Function.comp_def] using
      r.comp (measurePreserving_fst (μ:=std) (ν:=std))
  · have k := turn_normal a (-b) (by rw [neg_sq,h]) e
    exact ((measurePreserving_fst (μ:=std) (ν:=std)).comp k).congr (by fun_prop)
      (ae_of_all _ fun x => by simp [turn])

theorem combine_tilt (a b t x y : ℝ) (h : a^2+b^2=1) :
    tilt (a*t) x * tilt (b*t) y = tilt t (a*x+b*y) := by
  unfold tilt
  rw [← Real.exp_sub,← Real.exp_sub,← Real.exp_sub,← Real.exp_add]
  congr 1;linear_combination -(t^2)/2*h

noncomputable def joinCells (B : Block Y) (C : Block W) (a b : ℝ)
    (h : a^2+b^2=1) : Block (Y × W) where
  law t := (B.law (a*t)).prod (C.law (b*t))
  coord p := a*B.coord p.1 + b*C.coord p.2
  prob := by intro t;infer_instance
  proj := by
    simp only [mul_zero]
    exact (combine_normal a b h).comp (B.proj.prod C.proj)
  shift := by
    intro t
    simp only [mul_zero]
    have ma : Measurable (fun y => ENNReal.ofReal (tilt (a*t) (B.coord y))) :=
      ((tilt_meas _).comp B.proj.measurable).ennreal_ofReal
    have mb : Measurable (fun z => ENNReal.ofReal (tilt (b*t) (C.coord z))) :=
      ((tilt_meas _).comp C.proj.measurable).ennreal_ofReal
    have mx : Measurable (fun p : Y × W => ENNReal.ofReal (tilt (a*t) (B.coord p.1))) :=
      ma.comp measurable_fst
    have my : Measurable (fun p : Y × W => ENNReal.ofReal (tilt (b*t) (C.coord p.2))) :=
      mb.comp measurable_snd
    have : IsProbabilityMeasure ((C.law 0).withDensity
        (fun z => ENNReal.ofReal (tilt (b*t) (C.coord z)))) := by rw [← C.shift];infer_instance
    rw [B.shift (a*t),C.shift (b*t),density_left _ _ ma,density_right _ _ mb,
        ← withDensity_mul _ my mx]
    apply withDensity_congr_ae
    filter_upwards with p
    rw [Pi.mul_apply,mul_comm,← ENNReal.ofReal_mul (tilt_pos _ _).le,combine_tilt _ _ _ _ _ h]

theorem block_coordinate (B : Block Y) (m : ℝ) : MeasurePreserving B.coord (B.law m) (normal m) := by
  have hm := B.proj.measurable
  refine ⟨hm,?_⟩
  ext S hS
  rw [Measure.map_apply hm hS,B.shift m,normal_tilt m,withDensity_apply _ hS,
      ← lintegral_indicator hS,withDensity_apply _ (hS.preimage hm),← lintegral_indicator (hS.preimage hm)]
  have e := B.proj.lintegral_comp (((tilt_meas m).ennreal_ofReal).indicator hS)
  apply Eq.trans _ e
  apply lintegral_congr
  intro y;by_cases a : B.coord y ∈ S <;> simp [indicator,a]

end BeyondFit
