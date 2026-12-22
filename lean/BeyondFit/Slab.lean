import BeyondFit.Moment
import BeyondFit.Cells
import BeyondFit.RankOne
namespace BeyondFit
open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem small_ball (m : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → p*r ≤ (normal m).real (Ioc 0 r) := by
  let c := Real.exp (-((1+|m|)^2)/2)
  have hc : 0 < c := Real.exp_pos _
  have k := ENNReal.toReal_pos normZ_pos.ne' normZ_finite
  refine ⟨normZ.toReal⁻¹*c,by positivity,?_⟩
  intro r hr hu
  have e : normZ⁻¹ * ENNReal.ofReal c * ENNReal.ofReal r ≤ normal m (Ioc 0 r) := by
    rw [normal,withDensity_apply',← sub_zero r,← dx_length,sub_zero,← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h : |x-m| ≤ 1+|m| := (abs_sub x m).trans
      (add_le_add_left ((abs_of_pos hx.1).trans_le (hx.2.trans hu)) _)
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [sq_abs (x-m),abs_nonneg (x-m)]
  have t := ENNReal.toReal_mono (measure_ne_top (normal m) _) e
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal hc.le] at t

theorem independent_pole (d x q u v w K : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hk : 0 < K) (W : Triple ℝ → ℝ)
    (bound : ∀ y : Triple ℝ, y.1 ∈ Ioc (0:ℝ) 1 → y.2.1 ∈ Ioc (1:ℝ) 2 →
      y.2.2 ∈ Ioc (1:ℝ) 2 → |W y| ≤ K) :
    ¬ Integrable (fun y : Triple ℝ => |(v*y.2.1)*(w*y.2.2)/(u*y.1)-W y|)
      ((normal d).prod ((normal x).prod (normal q))) := by
  obtain ⟨p,hp,e⟩ := small_ball d
  let a := min 1 (v*w/(2*K*u))
  have ha : 0 < a := by unfold a;positivity
  let r := fun n : ℕ => a*(1/2)^n
  have hr : ∀ n, 0 < r n := by intro n;unfold r;positivity
  have hru : ∀ n, r n ≤ a := fun n =>
    mul_le_of_le_one_right ha.le (pow_le_one₀ (by norm_num) (by norm_num))
  have s : ∀ n, r n ≤ 1 := fun n => (hru n).trans (min_le_left _ _)
  have l : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul a
  let J := Ioc (1:ℝ) 2
  let A := fun n => Ioc (0:ℝ) (r n) ×ˢ J ×ˢ J
  have hx : 0 < (normal x).real J := gaussian_positive _ _ _ (by norm_num)
  have hq : 0 < (normal q).real J := gaussian_positive _ _ _ (by norm_num)
  apply infinite_mae _ (fun y => (v*y.2.1)*(w*y.2.2)) (fun y => u*y.1) W (fun n => u*r n)
    A (v*w) (p*((normal x).real J*(normal q).real J)/u) (by positivity) (by positivity)
    (fun n => mul_pos hu (hr n)) (by simpa using l.const_mul u)
    (fun _ => measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  · intro n
    unfold A
    rw [measureReal_prod_prod,measureReal_prod_prod]
    apply le_trans _ (mul_le_mul_of_nonneg_right (e _ (hr n) (s n))
      (mul_nonneg hx.le hq.le))
    field_simp
    exact le_of_eq (by ring)
  · intro n y hy
    obtain ⟨⟨y0,y1⟩,p1,p2⟩ := hy
    have z := bound y ⟨y0,y1.trans (s n)⟩ p1 p2
    have k := (le_div_iff₀ (by positivity : 0 < 2*K*u)).mp ((hru n).trans (min_le_right _ _))
    rw [abs_of_pos (mul_pos hu y0)]
    refine ⟨mul_pos hu y0,mul_le_mul_of_nonneg_left y1 hu.le,?_,?_⟩
    · apply le_trans _ (le_abs_self _)
      have a1 : 1 ≤ y.2.1 := p1.1.le
      have a2 : 1 ≤ y.2.2 := p2.1.le
      exact mul_le_mul (le_mul_of_one_le_right hv.le a1) (le_mul_of_one_le_right hw.le a2)
        hw.le (by nlinarith)
    · exact (mul_le_mul_of_nonneg_right z (mul_pos hu (hr n)).le).trans (by linarith)

end BeyondFit
