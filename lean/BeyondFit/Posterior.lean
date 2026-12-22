import BeyondFit.Information
import BeyondFit.Slices
namespace BeyondFit
open MeasureTheory Set
variable {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]

theorem split_posterior (ν : Measure W) [IsProbabilityMeasure ν]
    {p : W → ℝ} (hm : Measurable p) (hp : ∀ y, p y ∈ Icc (0:ℝ) 1) :
    let D := (∫ y, |p y-1/2| ∂ν) - |(∫ y, p y ∂ν)-1/2|
    0 ≤ D ∧ (0 < D ↔ 0 < ν {y | 1/2 < p y} ∧ 0 < ν {y | p y < 1/2}) := by
  let f := fun y => p y-1/2
  have a : Integrable (fun y => max (f y) 0) ν := by
    apply unit_integrable ν (by unfold f;fun_prop)
    intro y;exact ⟨le_max_right _ _,max_le (by unfold f;linarith [(hp y).2]) zero_le_one⟩
  have b : Integrable (fun y => max (-f y) 0) ν := by
    apply unit_integrable ν (by unfold f;fun_prop)
    intro y;exact ⟨le_max_right _ _,max_le (by unfold f;linarith [(hp y).1]) zero_le_one⟩
  have e : (∫ y, f y ∂ν) = (∫ y, p y ∂ν)-1/2 := by
    unfold f
    rw [integral_sub (unit_integrable ν hm hp) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  have i : Function.support (fun y => max (f y) 0) = {y | 1/2 < p y} := by
    ext y;change max (f y) 0 ≠ 0 ↔ _
    rw [ne_eq,max_eq_right_iff];simp [f]
  have j : Function.support (fun y => max (-f y) 0) = {y | p y < 1/2} := by
    ext y;change max (-f y) 0 ≠ 0 ↔ _
    rw [ne_eq,max_eq_right_iff];simp [f]
  obtain ⟨u,v⟩ := posterior_gap ν f a b
  rw [e] at u v
  rw [integral_pos_iff_support_of_nonneg_ae (f:=fun y => max (f y) 0) (ae_of_all ν fun _ => le_max_right _ _) a,
      integral_pos_iff_support_of_nonneg_ae (f:=fun y => max (-f y) 0) (ae_of_all ν fun _ => le_max_right _ _) b,i,j] at v
  refine ⟨le_trans ?_ u.ge,?_⟩
  · exact mul_nonneg (by norm_num) (le_min (integral_nonneg fun _ => le_max_right _ _)
      (integral_nonneg fun _ => le_max_right _ _))
  · exact sub_pos.trans v

theorem P2 (μ : Measure Y) [IsProbabilityMeasure μ] (ν : Y → Measure W)
    [∀ y, IsProbabilityMeasure (ν y)] (p : Y → W → ℝ)
    (hm : ∀ y, Measurable (p y)) (hp : ∀ y z, p y z ∈ Icc (0:ℝ) 1)
    (mc : Measurable (fun y => ∫ z, p y z ∂ν y))
    (mf : Measurable (fun y => ∫ z, |p y z-1/2| ∂ν y)) :
    let coarse := fun y => 1/2-|(∫ z, p y z ∂ν y)-1/2|
    let fine := fun y => 1/2-(∫ z, |p y z-1/2| ∂ν y)
    (∫ y, fine y ∂μ) ≤ (∫ y, coarse y ∂μ) ∧
    ((∫ y, fine y ∂μ) < (∫ y, coarse y ∂μ) ↔
      0 < μ {y | 0 < ν y {z | 1/2 < p y z} ∧ 0 < ν y {z | p y z < 1/2}}) := by
  intro coarse fine
  have h := fun y => split_posterior (ν y) (hm y) (hp y)
  have l : ∀ y, fine y ≤ coarse y := fun y => sub_le_sub_left (sub_nonneg.mp (h y).1) _
  have a : ∀ y, 0 ≤ fine y := by
    intro y
    have e : ∀ z, |p y z-1/2| ≤ 1/2 := by
      intro z;exact abs_le.mpr ⟨by linarith [(hp y z).1],by linarith [(hp y z).2]⟩
    have g := integral_mono (unit_integrable (ν y) (f:=fun z => |p y z-1/2|)
      (by fun_prop) (fun z => ⟨abs_nonneg _,by linarith [e z]⟩))
      (integrable_const _) e
    rw [integral_const,probReal_univ,one_smul] at g
    exact sub_nonneg.mpr g
  have b : ∀ y, coarse y ≤ 1 := by intro y;unfold coarse;linarith [abs_nonneg ((∫ z, p y z ∂ν y)-1/2)]
  have i := unit_integrable μ (f:=fine) (measurable_const.sub mf)
    (fun y => ⟨a y,(l y).trans (b y)⟩)
  have j := unit_integrable μ (f:=coarse)
    (measurable_const.sub (continuous_abs.measurable.comp (mc.sub measurable_const)))
    (fun y => ⟨(a y).trans (l y),b y⟩)
  refine ⟨integral_mono i j l,?_⟩
  rw [← sub_pos,← integral_sub j i,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all μ fun y => sub_nonneg.mpr (l y)) (j.sub i)]
  apply iff_of_eq
  congr 2
  ext y
  change coarse y-fine y ≠ 0 ↔ _
  rw [show coarse y-fine y ≠ 0 ↔ 0 < coarse y-fine y from
    ⟨fun e => lt_of_le_of_ne (sub_nonneg.mpr (l y)) (Ne.symm e),fun e => e.ne'⟩]
  unfold coarse fine
  rw [sub_sub_sub_cancel_left]
  exact (h y).2

end BeyondFit
