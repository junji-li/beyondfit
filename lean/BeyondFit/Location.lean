import BeyondFit.Normal

namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal

theorem shift_normal (m : ℝ) : MeasurePreserving (fun x => x+m) (normal 0) (normal m) := by
  refine ⟨(dx_add m).measurable,?_⟩
  ext S hS
  rw [Measure.map_apply (dx_add m).measurable hS,normal,normal,
    withDensity_apply' _ _,withDensity_apply' _ _,
    ← (dx_add m).setLIntegral_comp_preimage hS (pdf_meas m)]
  simp only [pdf,sub_zero,add_sub_cancel_right]

theorem reverse_normal (m : ℝ) : MeasurePreserving (fun x => m-x) (normal 0) (normal m) := by
  refine ⟨(dx_reverse m).measurable,?_⟩
  ext S hS
  rw [Measure.map_apply (dx_reverse m).measurable hS,normal,normal,
    withDensity_apply' _ _,withDensity_apply' _ _,
    ← (dx_reverse m).setLIntegral_comp_preimage hS (pdf_meas m)]
  simp only [pdf,sub_zero,show ∀ x, m-x-m = -x by intro x;ring,bell,neg_sq]

theorem lower_mass (m x : ℝ) : (normal m).real (Iic x) = Phi (x-m) := by
  unfold Phi
  rw [measureReal_def,← (shift_normal m).map_eq,
    Measure.map_apply (shift_normal m).measurable measurableSet_Iic]
  have e : (fun z => z+m) ⁻¹' Iic x = Iic (x-m) := by ext; simp [le_sub_iff_add_le]
  rw [e]; rfl

theorem upper_mass (m x : ℝ) : (normal m).real (Ici x) = Phi (m-x) := by
  unfold Phi
  rw [measureReal_def,← (reverse_normal m).map_eq,
    Measure.map_apply (reverse_normal m).measurable measurableSet_Ici]
  have e : (fun z => m-z) ⁻¹' Ici x = Iic (m-x) := by
    ext; simp only [mem_preimage,mem_Ici,mem_Iic]; constructor <;> intro <;> linarith
  rw [e]; rfl

theorem normal_null (m x : ℝ) : normal m {x} = 0 := by
  rw [normal,withDensity_apply']
  have h : dx {x} = 0 := by simp [dx,StieltjesFunction.measure_singleton,StieltjesFunction.id_leftLim]
  simp [Measure.restrict_eq_zero.mpr h]

theorem gaussian_cap (m a b : ℝ) (h : a ≤ b) :
    (normal m).real (Ioc a b) ≤ normZ.toReal⁻¹*(b-a) := by
  have ht := ENNReal.inv_ne_top.mpr normZ_pos.ne'
  have k : normal m (Ioc a b) ≤ normZ⁻¹ * ENNReal.ofReal (b-a) := by
    rw [normal,withDensity_apply',← dx_length,← setLIntegral_const]
    exact lintegral_mono fun x => (mul_le_mul_right (bell_bound (x-m)) normZ⁻¹).trans (mul_one _).le
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ht ENNReal.ofReal_ne_top) k
  rwa [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at e

theorem normal_interval (m a b : ℝ) (h : a ≤ b) :
    (normal m).real (Ioc a b) = Phi (b-m) - Phi (a-m) := by
  rw [← lower_mass,← lower_mass, ← Iic_sdiff_Iic,
    measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]

theorem gaussian_positive (m a b : ℝ) (h : a < b) :
    0 < (normal m).real (Ioc a b) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [normal,withDensity_apply']
  intro he
  have ha := (lintegral_eq_zero_iff (pdf_meas m)).mp he
  have hn : ∀ᵐ _ : ℝ ∂dx.restrict (Ioc a b), False := by
    filter_upwards [ha] with x hx
    exact (ne_of_gt (ENNReal.mul_pos (ENNReal.inv_pos.mpr normZ_finite).ne' (bell_positive (x-m)).ne')) hx
  have hz : dx (Ioc a b) = 0 := by
    rw [ae_iff] at hn
    simpa only [not_false_eq_true,Set.ofPred_true, Measure.restrict_apply_univ] using hn
  rw [dx_length] at hz
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))) hz

end BeyondFit
