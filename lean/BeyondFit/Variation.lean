import BeyondFit.Sharp
namespace BeyondFit
open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem Phi_lip (x y : ℝ) :
    |Phi x-Phi y| ≤ normZ.toReal⁻¹ * |x-y| := by
  have h : ∀ a b : ℝ, a ≤ b → Phi b - Phi a ≤ normZ.toReal⁻¹ * (b-a) := by
    intro a b hab
    simpa only [normal_interval 0 a b hab,sub_zero] using gaussian_cap 0 a b hab
  rcases le_total x y with e|e
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (Phi_mono e)),
        abs_of_nonneg (sub_nonneg.mpr e)]
    exact h x y e
  · rw [abs_of_nonneg (sub_nonneg.mpr (Phi_mono e)),abs_of_nonneg (sub_nonneg.mpr e)]
    exact h y x e

theorem Phi_continuous : Continuous Phi := by
  apply LipschitzWith.continuous (K:=⟨normZ.toReal⁻¹,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact Phi_lip x y

theorem Phi_zero : Phi 0 = 1/2 := by
  have e := Phi_symm 0; rw [neg_zero] at e; linarith

theorem Phi_pos (z : ℝ) : 0 < Phi z := by
  have h := gaussian_positive 0 (z-1) z (by linarith)
  exact h.trans_le (measureReal_mono (fun _ hx => hx.2))

theorem Phi_top : Tendsto Phi atTop (𝓝 1) := by
  have e := tendsto_measure_iUnion_atTop (μ:=normal 0)
    (s:=fun z : ℝ => Iic z) (fun _ _ h => Iic_subset_Iic.mpr h)
  rw [iUnion_Iic,measure_univ] at e
  change Tendsto (fun x => ((normal 0) (Iic x)).toReal) atTop (𝓝 1)
  simpa only [Function.comp_def,ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal (a:=1) (by simp)).comp e

theorem Phi_bot : Tendsto Phi atBot (𝓝 0) := by
  have e := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (Phi_top.comp tendsto_neg_atBot_atTop)
  simpa only [Function.comp_def,Phi_symm,sub_sub_cancel,sub_self] using e

theorem ordered_variation (m n : ℝ) (h : m ≤ n) (E : Set ℝ) (hE : MeasurableSet E) :
    (normal m).real E - (normal n).real E ≤ 1-2*Phi (-|m-n|/2) := by
  let a := (m+n)/2
  have e := compare_normal n m 0 (Iic a \ E) (measurableSet_Iic.diff hE) (by
    intro x hx; have k : x ≤ (m+n)/2 := hx.1
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)])
  have f := compare_normal m n 0 (E \ Iic a) (hE.diff measurableSet_Iic) (by
    intro x hx; have k : ¬ x ≤ (m+n)/2 := hx.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge k))])
  rw [Real.exp_zero,one_mul] at e f
  have step : ∀ u, (normal u).real E - (normal u).real (Iic a) =
      (normal u).real (E \ Iic a) - (normal u).real (Iic a \ E) := by
    intro u
    have g := measureReal_inter_add_sdiff (μ:=normal u) (s:=Iic a) hE
    rw [inter_comm] at g
    linarith [measureReal_inter_add_sdiff (μ:=normal u) (s:=E) (t:=Iic a) measurableSet_Iic]
  have d := step m
  have j := step n
  rw [lower_mass,show a-m = (n-m)/2 by unfold a;ring] at d
  rw [lower_mass,show a-n = -((n-m)/2) by unfold a;ring,Phi_symm] at j
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),neg_div,Phi_symm]
  linarith

theorem variation (m n : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    (normal m).real E - (normal n).real E ≤ 1-2*Phi (-|m-n|/2) := by
  rcases le_total m n with h|h
  · exact ordered_variation m n h E hE
  · have e := ordered_variation n m h Eᶜ hE.compl
    rw [probReal_compl_eq_one_sub hE,probReal_compl_eq_one_sub hE,abs_sub_comm n] at e
    linarith

theorem shift_cap (m n : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    (normal m).real E - (normal n).real E ≤ normZ.toReal⁻¹ * |m-n| := by
  apply (variation m n E hE).trans
  have e := Phi_lip (|m-n|/2) (-|m-n|/2)
  rw [neg_div,Phi_symm,show |m-n|/2 - -(|m-n|/2) = |m-n| by ring,abs_abs] at e
  rw [neg_div,Phi_symm]
  linarith [(abs_le.mp e).2]

theorem minimax_pair (κ : ℝ) (hk : 0 ≤ κ) (E : Set ℝ) (hE : MeasurableSet E) :
    Phi (-κ/2) ≤ max ((normal 0).real E) ((normal κ).real Eᶜ) ∧
    max ((normal 0).real (Ici (κ/2))) ((normal κ).real (Ici (κ/2))ᶜ) = Phi (-κ/2) := by
  have h := variation κ 0 E hE
  rw [sub_zero,abs_of_nonneg hk] at h
  constructor
  · rw [probReal_compl_eq_one_sub hE]
    linarith [le_max_left ((normal 0).real E) (1-(normal κ).real E),
      le_max_right ((normal 0).real E) (1-(normal κ).real E)]
  · rw [probReal_compl_eq_one_sub measurableSet_Ici,upper_mass,upper_mass,
      show κ-κ/2=κ/2 by ring,zero_sub,neg_div,Phi_symm,max_self]

end BeyondFit
