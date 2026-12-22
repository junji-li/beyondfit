import BeyondFit.Bounds
import BeyondFit.Tight
namespace BeyondFit
open MeasureTheory Set
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem certified_bounds (Z : Draw Y) (hu : MeasurePreserving Z.u μ (normal 0))
    (hv : MeasurePreserving Z.v μ (normal 0)) (hw : MeasurePreserving Z.w μ (normal 0))
    {A : Set (Y × ℝ)} (ha : MeasurableSet A) :
    let f := truth Z (fun _ => 0.0005) 0
    let v := plug Z (fun _ => 0.0005) 0
    let d := standardized Z (fun _ => 0.0005) (fun _ => 1/64) 0
    (1-beta4)/2 * max 0 (central - 2*(0.0017*cap64)) ≤ coarseRisk μ (1/32) (1/64) f d A ∧
    signedRisk μ (1/32) (1/64) f v d ≤ beta4+0.0017*cap64 := by
  intro f v d
  have m : MeasurableSet (Good Z) :=
    (measurableSet_le (continuous_abs.measurable.comp Z.hu) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp Z.hv) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp Z.hw) measurable_const))
  obtain ⟨p,q,r,_⟩ := training_ms Z (fun _ => 0.0005) (fun _ => 1/64) 0
  apply finite_risks_at μ 0.0017 (by norm_num) p q r ha m (good_mass μ Z hu hv hw)
  intro y hy
  have e : ∀ x c : ℝ, |x| ≤ 4 → |c+0.0005*x-c| ≤ 0.002 := by
    intro x c hx;rw [add_sub_cancel_left,abs_mul];norm_num;linarith
  let D := 1+0.0005*Z.u y
  let X := 1/2+0.0005*Z.v y
  let Q := 1/2+0.0005*Z.w y
  obtain ⟨a,b,c⟩ := tight_box D X Q (e _ _ hy.1)
    (by rw [show (0.5:ℝ)=1/2 by norm_num];exact e _ (1/2) hy.2.1)
    (by rw [show (0.5:ℝ)=1/2 by norm_num];exact e _ (1/2) hy.2.2)
  rw [show (0.5:ℝ)=1/2 by norm_num] at b c
  refine ⟨?_,?_,?_⟩
  · exact b
  · exact c
  · change |(forecast D X Q (fit D X 2) (fit D Q 2)-3/16)/(1/64)| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<1/64)]
    linarith

theorem T2_finite (Z : Draw Y) (hu : MeasurePreserving Z.u μ (normal 0))
    (hv : MeasurePreserving Z.v μ (normal 0)) (hw : MeasurePreserving Z.w μ (normal 0))
    {A : Set (Y × ℝ)} (ha : MeasurableSet A) :
    let f := truth Z (fun _ => 0.0005) 0
    let v := plug Z (fun _ => 0.0005) 0
    let d := standardized Z (fun _ => 0.0005) (fun _ => 1/64) 0
    (1-beta4)/2 * max 0 (central - 2*(0.004*cap64)) ≤ coarseRisk μ (1/32) (1/64) f d A ∧
    signedRisk μ (1/32) (1/64) f v d ≤ beta4+0.004*cap64 := by

  intro f v d
  obtain ⟨e,k⟩ := certified_bounds μ Z hu hv hw ha
  have p : 0 ≤ cap64 := by unfold cap64; positivity
  have t := analytic_constants.1
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl
    (by linarith : central - 2*(0.004*cap64) ≤ central - 2*(0.0017*cap64)))
      (by linarith)) e,k.trans (by linarith)⟩

/-- The printed inequalities follow by rational comparison inside Lean.
No decimal CDF, normalization constant or numerical oracle enters here. -/
theorem T2_certified (Z : Draw Y) (hu : MeasurePreserving Z.u μ (normal 0))
    (hv : MeasurePreserving Z.v μ (normal 0)) (hw : MeasurePreserving Z.w μ (normal 0))
    {A : Set (Y × ℝ)} (ha : MeasurableSet A) :
    let f := truth Z (fun _ => 0.0005) 0
    let v := plug Z (fun _ => 0.0005) 0
    let d := standardized Z (fun _ => 0.0005) (fun _ => 1/64) 0

    let R := coarseRisk μ (1/32) (1/64) f d A
    let S := signedRisk μ (1/32) (1/64) f v d
    0.37112352 ≤ R ∧ S ≤ 0.10231926 ∧ 0.2688 < R-S := by
  intro f v d R S
  obtain ⟨e,k⟩ := certified_bounds μ Z hu hv hw ha
  obtain ⟨g,h,j⟩ := analytic_constants
  have u : (1-0.005)/2 * (0.775:ℝ) ≤ R := (mul_le_mul
    (show (1-0.005)/2 ≤ (1-beta4)/2 by linarith) (h.trans (le_max_right 0 _))
    (by norm_num) (by linarith)).trans e
  have w : S ≤ 0.005+0.08 := k.trans (add_le_add g j)
  exact ⟨by linarith,by linarith,by linarith⟩

end BeyondFit
