import BeyondFit.Base
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecificLimits.Basic

/-! Standard normal probability from the normalized exponential kernel.
Lebesgue measure is the Stieltjes measure of the identity. No CDF
or Gaussian-tail inequality is assumed. -/
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal

noncomputable abbrev dx : Measure ℝ := StieltjesFunction.id.measure
noncomputable def bell (x : ℝ) := ENNReal.ofReal (Real.exp (-(x^2)/2))
noncomputable def normZ := ∫⁻ x, bell x ∂dx

theorem dx_length (a b : ℝ) : dx (Ioc a b) = ENNReal.ofReal (b-a) := by
  simp [dx,StieltjesFunction.measure_Ioc]

theorem dx_closed (a b : ℝ) : dx (Icc a b) = ENNReal.ofReal (b-a) := by
  simp [dx,StieltjesFunction.measure_Icc,StieltjesFunction.id_leftLim]

theorem dx_add (m : ℝ) : MeasurePreserving (fun x => x+m) dx dx := by
  refine ⟨measurable_id.add measurable_const, Eq.symm (Measure.ext_of_Ioc _ _ ?_)⟩
  intro a b _
  rw [Measure.map_apply (show Measurable (fun x : ℝ => x+m) by fun_prop) measurableSet_Ioc]
  have h : (fun x => x+m) ⁻¹' Ioc a b = Ioc (a-m) (b-m) := by
    ext x; simp only [mem_preimage,mem_Ioc,sub_lt_iff_lt_add, le_sub_iff_add_le]
  rw [h,dx_length,dx_length]; congr 1; ring

theorem dx_reverse (m : ℝ) : MeasurePreserving (fun x => m-x) dx dx := by
  refine ⟨measurable_const.sub measurable_id, Eq.symm (Measure.ext_of_Ioc _ _ ?_)⟩
  intro a b _
  rw [Measure.map_apply (show Measurable (fun x : ℝ => m-x) by fun_prop) measurableSet_Ioc]
  have h : (fun x => m-x) ⁻¹' Ioc a b = Ico (m-b) (m-a) := by
    ext x; simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [h,dx_length]
  simp only [dx,StieltjesFunction.measure_Ico,StieltjesFunction.id_leftLim]
  congr 1; ring

theorem bell_meas : Measurable bell :=
  (show Continuous (fun x : ℝ => Real.exp (-(x^2)/2)) by fun_prop).measurable.ennreal_ofReal

theorem bell_bound (x : ℝ) : bell x ≤ 1 := by
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

theorem bell_positive (x : ℝ) : 0 < bell x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem normZ_pos : 0 < normZ := by
  have h : (∫⁻ _ in Icc (0:ℝ) 1, bell 1 ∂dx) ≤ ∫⁻ x in Icc (0:ℝ) 1, bell x ∂dx := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hx.1,hx.2]))
  rw [setLIntegral_const,dx_closed] at h
  refine lt_of_lt_of_le ?_ (h.trans (lintegral_mono_set (subset_univ _ ) |>.trans ?_))
  · simpa using bell_positive 1
  · simp [normZ]

theorem normZ_finite : normZ ≠ ⊤ := by
  let S := fun n : ℕ => {x : ℝ | (n:ℝ) ≤ |x| ∧ |x| < n+1}
  let r := ENNReal.ofReal (Real.exp (-1/2))
  have rs : r < 1 := by
    rw [show r = _ from rfl, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have cover : (⋃ n, S n) = univ := by
    ext x; simp only [mem_iUnion,S,mem_ofPred,mem_univ,iff_true]
    exact ⟨⌊|x|⌋₊,Nat.floor_le (abs_nonneg x),Nat.lt_floor_add_one _⟩
  have size : ∀ n, dx (S n) ≤ 2 := by
    intro n
    have sub : S n ⊆ Icc (n:ℝ) (n+1) ∪ Icc (-(n:ℝ)-1) (-n) := by
      rintro x ⟨h,k⟩
      rcases le_total 0 x with e|e
      · rw [abs_of_nonneg e] at h k; exact Or.inl ⟨h,k.le⟩
      · rw [abs_of_nonpos e] at h k; exact Or.inr ⟨by linarith,by linarith⟩
    apply (measure_mono sub).trans
    apply (measure_union_le _ _).trans
    rw [dx_closed,dx_closed,show (n:ℝ)+1-n=1 by ring,show -(n:ℝ)-(-n-1)=1 by ring]
    norm_num
  have part : ∀ n, (∫⁻ x in S n, bell x ∂dx) ≤ r^n * 2 := by
    intro n
    have b : ∀ x ∈ S n, bell x ≤ r^n := by
      intro x hx
      unfold r bell
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have e : (n:ℝ) ≤ |x| := hx.1
      have k : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
      nlinarith [sq_abs x, abs_nonneg x]
    have ms : MeasurableSet (S n) :=
      (measurableSet_le measurable_const (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable)).inter
        (measurableSet_lt (show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable) measurable_const)
    calc
      _ ≤ ∫⁻ _ in S n, r^n ∂dx := lintegral_mono_ae ((ae_restrict_mem ms).mono b)
      _ = r^n * dx (S n) := setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right (size n) _
  have h := lintegral_iUnion_le (μ := dx) S bell
  rw [cover,Measure.restrict_univ] at h
  refine ne_of_lt (lt_of_le_of_lt (h.trans (ENNReal.tsum_le_tsum part)) ?_)
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top ((tsum_geometric_lt_top).mpr rs) (by norm_num)

noncomputable def pdf (m x : ℝ) := normZ⁻¹ * bell (x-m)
noncomputable def normal (m : ℝ) := dx.withDensity (pdf m)
noncomputable def Phi (x : ℝ) := (normal 0).real (Iic x)

theorem pdf_meas (m : ℝ) : Measurable (pdf m) :=
  measurable_const.mul (bell_meas.comp (measurable_id.sub measurable_const))

theorem normal_prob (m : ℝ) : IsProbabilityMeasure (normal m) := by
  constructor
  rw [normal,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold pdf
  rw [lintegral_const_mul _ (show Measurable (fun x => bell (x-m)) from bell_meas.comp (measurable_id.sub measurable_const))]
  have e : (∫⁻ x, bell (x-m) ∂dx) = normZ := by
    simpa only [sub_eq_add_neg,normZ] using (dx_add (-m)).lintegral_comp bell_meas
  exact (congrArg (normZ⁻¹ * ·) e).trans (ENNReal.inv_mul_cancel normZ_pos.ne' normZ_finite)

attribute [instance] normal_prob

end BeyondFit
