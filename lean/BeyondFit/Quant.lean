import BeyondFit.FiniteLaw
namespace BeyondFit
open MeasureTheory Set

theorem lower_band (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 1) :
    normZ.toReal⁻¹*(1-y^2/2)*(y-x) ≤ Phi y-Phi x := by
  have h : 0 ≤ 1-y^2/2 := by nlinarith
  have k : normZ⁻¹ * ENNReal.ofReal (1-y^2/2) * ENNReal.ofReal (y-x) ≤ normal 0 (Ioc x y) := by
    rw [normal,withDensity_apply',← dx_length x y,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (Real.add_one_le_exp _)
    have a := hz.1
    have b := hz.2
    nlinarith
  have e := ENNReal.toReal_mono (measure_ne_top (normal 0) _) k
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal h,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hy)] at e
  have g := normal_interval 0 x y hy
  rw [sub_zero,sub_zero] at g
  exact e.trans_eq g

theorem exp_sixteen (t : ℝ) (h : 0 ≤ t) : (1+t/16)^16 ≤ Real.exp t := by
  have g := pow_le_pow_left₀ (show 0 ≤ t/16+1 by positivity) (Real.add_one_le_exp (t/16)) 16
  rw [← Real.exp_nat_mul,show (16:ℕ)*(t/16) = t by norm_num;ring,add_comm] at g
  exact g

theorem compare_tail (x y k : ℝ) (hx : y ≤ x) (hk : k ≤ Real.exp ((x^2-y^2)/2)) :
    k * Phi (-x) ≤ Phi (-y) := by
  have g := compare_normal 0 (y-x) ((x^2-y^2)/2) (Iic (-x)) measurableSet_Iic (by
    intro z hz
    have e : z ≤ -x := hz
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr e)])
  rw [lower_mass,lower_mass,sub_zero,show -x-(y-x) = -y by ring] at g
  exact (mul_le_mul_of_nonneg_right hk (Phi_unit _).1).trans g

theorem analytic_constants :
    beta4 ≤ 0.005 ∧ central - 2*(0.0017*cap64) ≥ 0.775 ∧ 0.0017*cap64 ≤ 0.08 := by
  have b := compare_tail 4 0 600 (by norm_num)
    (by apply le_trans _ (exp_sixteen _ (by norm_num));norm_num)
  rw [neg_zero,Phi_zero] at b
  have g := compare_tail 1.872 0.75 4 (by norm_num)
    (by apply le_trans _ (exp_sixteen _ (by norm_num));norm_num)
  have f := compare_tail 2 0.75 5 (by norm_num)
    (by apply le_trans _ (exp_sixteen _ (by norm_num));norm_num)
  rw [Phi_symm,Phi_symm] at g
  rw [Phi_symm 0.75] at f
  have e := lower_band 0 0.75 (by norm_num) (by norm_num) (by norm_num)
  have u := lower_band 0 0.5 (by norm_num) (by norm_num) (by norm_num)
  have v := lower_band 0.5 1 (by norm_num) (by norm_num) (by norm_num)
  rw [Phi_zero] at e u
  have z : 0 ≤ normZ.toReal⁻¹ := by positivity
  unfold central beta4 cap64
  exact ⟨by linarith,by linarith,by linarith [(Phi_unit 1).2]⟩

end BeyondFit
