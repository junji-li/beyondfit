import BeyondFit.Known
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y]

theorem width_integral (P : Measure Y) [IsFiniteMeasure P] {w : Y → ℝ} (hw : Measurable w) :
    (∫⁻ t in Ioi (0:ℝ), P {y | t ≤ w y} ∂dx) = ∫⁻ y, ENNReal.ofReal (w y) ∂P := by
  let S := {p : Y × ℝ | p.2 ≤ w p.1}
  have ms : MeasurableSet S := measurableSet_le measurable_snd (hw.comp measurable_fst)
  have e := Measure.prod_apply_symm (μ:=P) (ν:=dx.restrict (Ioi 0)) ms
  rw [Measure.prod_apply ms] at e
  refine e.symm.trans ?_
  apply lintegral_congr
  intro y
  have h : Prod.mk y ⁻¹' S = Iic (w y) := rfl
  rw [h,Measure.restrict_apply measurableSet_Iic,inter_comm,Ioi_inter_Iic,dx_length,sub_zero]

theorem C1_tail (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {α : ℝ} (a : 1-α ≤ P.real A) (b : 1-α ≤ Q.real B)
    {w : Y → ℝ} (hw : Measurable w) (gap : Y → ℝ) (h : ∀ y ∈ A ∩ B, gap y ≤ w y) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((P ⊓ Q).real {y | t ≤ gap y}-2*α) ∂dx) ≤
      ∫⁻ y, ENNReal.ofReal (w y) ∂P := by
  have e : ∀ S, (P ⊓ Q).real S ≤ P.real S :=
    fun S => ENNReal.toReal_mono (measure_ne_top P S) (Measure.le_iff'.mp inf_le_left S)
  have f : ∀ S, (P ⊓ Q).real S ≤ Q.real S :=
    fun S => ENNReal.toReal_mono (measure_ne_top Q S) (Measure.le_iff'.mp inf_le_right S)
  have : IsFiniteMeasure (P ⊓ Q) := ⟨lt_of_le_of_lt (Measure.le_iff'.mp inf_le_left univ)
    (measure_lt_top P univ)⟩
  rw [← width_integral P hw]
  apply lintegral_mono
  intro t
  have g := common_mass (P ⊓ Q) P A B {y | t ≤ w y} {y | t ≤ gap y} α
    ((e _).trans (by rw [probReal_compl_eq_one_sub ha];linarith))
    ((f _).trans (by rw [probReal_compl_eq_one_sub hb];linarith))
    (fun y hy => (show t ≤ gap y from hy.1).trans (h y hy.2)) (e _)
  exact (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans g)).trans ENNReal.ofReal_toReal_le

end BeyondFit
