import BeyondFit.Sector
import BeyondFit.Decision
namespace BeyondFit
open MeasureTheory Set Real Filter Topology

theorem angle_linear (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ π/2) : angleMass a = a/(2*π) := by
  have p := pi_pos
  let D := fun t => angleMass t - t/(2*π)
  have k : D (π/2) = 0 := by unfold D;rw [angle_quarter];field_simp;ring
  have ad : ∀ x y, 0 ≤ x → 0 ≤ y → x+y ≤ π/2 → D (x+y) = D x + D y := by
    intro x y u v h;unfold D;rw [angle_add x y u v h];ring
  have e : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ π/2 → 2^n*|D t| ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro t u v
      have g : t/(2*π) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h : 0 ≤ angleMass t := measureReal_nonneg
      have j : angleMass t ≤ 1 := measureReal_le_one
      rw [pow_zero,one_mul,abs_le]
      unfold D
      constructor <;> linarith [div_nonneg u (by positivity : (0:ℝ) ≤ 2*π)]
    | succ n ih =>
      intro t u v
      obtain ⟨x,l,r,w⟩ : ∃ x, 0 ≤ x ∧ x ≤ π/2 ∧ D x = 2*D t := by
        rcases le_or_gt (t+t) (π/2) with h|h
        · exact ⟨t+t,add_nonneg u u,h,by rw [ad _ _ u u h];ring⟩
        · have c := ad t (π/2-t) u (by linarith) (by linarith)
          have d := ad (2*t-π/2) (π/2-t) (by linarith) (by linarith) (by linarith)
          rw [show t+(π/2-t) = π/2 by ring,k] at c
          rw [show 2*t-π/2+(π/2-t) = t by ring] at d
          exact ⟨2*t-π/2,by linarith,by linarith,by linarith⟩
      have h := ih x l r
      rw [w,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc,← pow_succ] at h
      exact h
  by_contra h
  have hn : 0 < |D a| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,f⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
    |>.eventually_gt_atTop (1/|D a|)).exists
  exact (not_lt.mpr (e n a ha hu)) ((div_lt_iff₀ hn).mp f)

theorem positive_wedge (k : ℝ) :
    wedge (π/2-arctan k) = {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ≤ -k*|p.1|} := by
  ext p
  simp only [wedge,scoreAt,mem_ofPred_eq,cos_pi_div_two_sub,sin_pi_div_two_sub]
  have c := cos_arctan_pos k
  have h := tan_arctan k
  rw [tan_eq_sin_div_cos,div_eq_iff c.ne'] at h
  apply and_congr_right
  intro hp
  rw [abs_of_pos hp,h]
  conv_rhs => rw [← mul_le_mul_iff_right₀ c]
  constructor <;> intro f <;> nlinarith

theorem angular_integral (k : ℝ) (hk : 0 ≤ k) :
    (∫ z, Phi (-k*|z|) ∂std) = 1/2 - π⁻¹ * arctan k := by
  let f := fun z : ℝ => Phi (-k*|z|)
  have hm : Measurable f := by have := Phi_continuous.measurable;unfold f;fun_prop
  let g := fun z => if 0 < z then f z else 0
  have mg : Measurable g := hm.ite measurableSet_Ioi measurable_const
  have ig := unit_integrable std mg (by
    intro z;unfold g;split
    · exact Phi_unit _
    · exact ⟨le_rfl,zero_le_one⟩)
  have E : angleMass (π/2-arctan k) = ∫ z, g z ∂std := by
    rw [angleMass,slice_prob _ _ (wedge_ms _),positive_wedge]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : 0 < z
    · rw [show Prod.mk z ⁻¹' {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ≤ -k*|p.1|} = Iic (-k*|z|) by
        ext x;simp [h]]
      exact (if_pos h : g z = f z).symm
    · simp [g,h]
  have R : MeasurePreserving (fun z : ℝ => -z) std std := by
    simpa only [zero_sub] using reverse_normal 0
  have j : (∫ z, g (-z) ∂std) = ∫ z, g z ∂std := by
    conv_rhs => rw [← R.map_eq,integral_map R.measurable.aemeasurable mg.aestronglyMeasurable]
  have i := unit_integrable std (mg.comp R.measurable) (by
    intro z;change g (-z) ∈ Icc (0:ℝ) 1;unfold g;split
    · exact Phi_unit _
    · exact ⟨le_rfl,zero_le_one⟩)
  have d : (∫ z, f z ∂std) = ∫ z, g z + g (-z) ∂std := by
    apply integral_congr_ae
    have ez : ∀ᵐ z ∂std, z ≠ 0 := by
      rw [ae_iff];simp [std,normal_null]
    filter_upwards [ez] with z hz
    rcases lt_or_gt_of_ne hz with l|l
    · simp [g,f,not_lt.mpr l.le,neg_pos.mpr l]
    · simp [g,f,l,not_lt.mpr (neg_nonpos.mpr l.le)]
  change (∫ z, f z ∂std) = _
  change Integrable (fun z => g (-z)) std at i
  rw [d,integral_add ig i,j,← E,angle_linear _ (by linarith [arctan_lt_pi_div_two k])
    (by linarith [arctan_nonneg.mpr hk])]
  have := pi_pos
  field_simp;ring

end BeyondFit
