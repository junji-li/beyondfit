import BeyondFit.Cells
import BeyondFit.Benchmark
namespace BeyondFit
open MeasureTheory Set Filter Topology

noncomputable def cellsDraw : Draw (Triple ℝ) where
  u x := x.1/2
  v x := rt3/2*x.2.1
  w x := rt3/2*x.2.2
  hu := by fun_prop
  hv := by fun_prop
  hw := by fun_prop

noncomputable def diff3 (p : Triple ℝ) := (p.1-p.2.1)/2
noncomputable def level3 (p : Triple ℝ) := p.2.2-(p.1+p.2.1)/2

theorem raw_contrasts (x : Triple (Triple ℝ)) :
    let p := cellMap x
    let a := (diff3 x.1,diff3 x.2.1,diff3 x.2.2)
    let b := (level3 x.1,level3 x.2.1,level3 x.2.2)
    cellsDraw.u p.1 = diff3 a ∧ cellsDraw.v p.1 = level3 a ∧
    cellsDraw.w p.1 = diff3 b ∧ 3/2*p.2 = level3 b := by
  simp only [cellsDraw,cellMap,project,diff3,level3]
  constructor
  · linear_combination (x.1.1-x.1.2.1-x.2.1.1+x.2.1.2.1)/8 * rt_sq
  constructor
  · linear_combination (2*(x.2.2.1-x.2.2.2.1)-(x.1.1-x.1.2.1)-(x.2.1.1-x.2.1.2.1))/24 *
      (rt3^2 * rt_sq + 2 * rt3_sq)
  constructor
  · linear_combination (2*x.1.2.2-x.1.1-x.1.2.1-(2*x.2.1.2.2-x.2.1.1-x.2.1.2.1))/24 *
      (rt3^2 * rt_sq + 2 * rt3_sq)
  · linear_combination (2*(2*x.2.2.2.2-x.2.2.1-x.2.2.2.1)-(2*x.1.2.2-x.1.1-x.1.2.1)-
      (2*x.2.1.2.2-x.2.1.1-x.2.1.2.1))/24 * (rt3^2 * rt_sq + 2 * rt3_sq)

noncomputable abbrev root217 := Real.sqrt 217
theorem root217_sq : root217^2 = 217 := Real.sq_sqrt (by norm_num)
theorem root217_pos : 0 < root217 := by unfold root217;positivity

theorem gradient_law : MeasurePreserving (fun x => gradient cellsDraw x / (root217/48))
    gauss₃ std := by
  have hr := root217_pos
  have h := turn_normal (rt/2) (rt/2) (by nlinarith [rt_sq])
    (by intro e;nlinarith [rt_sq])
  have k := turn_normal (-1/root217) (-6*rt*rt3/root217) (by
    field_simp
    linear_combination 36*rt3^2*rt_sq + 72*rt3_sq - root217_sq)
    (by intro e;field_simp at e;nlinarith [root217_sq])
  have v := (measurePreserving_fst (μ:=std) (ν:=std)).comp
    (k.comp ((MeasurePreserving.id std).prod ((measurePreserving_snd (μ:=std) (ν:=std)).comp h)))
  refine v.congr (by unfold gradient cellsDraw;dsimp;fun_prop) (ae_of_all _ ?_)
  intro p
  change -1/root217*p.1 - -6*rt*rt3/root217*(rt/2*p.2.1+rt/2*p.2.2) = _
  simp only [gradient,cellsDraw]
  field_simp
  linear_combination 2304*rt3*(p.2.1+p.2.2)*rt_sq

theorem gradient_mean :
    (∫ x, Phi (-|gradient cellsDraw x|) ∂gauss₃) =
    ∫ z, Phi (-(root217/48)*|z|) ∂std := by
  have h : Measurable (fun z : ℝ => Phi (-(root217/48)*|z|)) := by
    have := Phi_continuous.measurable
    fun_prop
  conv_rhs => rw [← gradient_law.map_eq,integral_map gradient_law.measurable.aemeasurable
    h.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  have hp : 0 < root217/48 := by have := root217_pos;positivity
  rw [abs_div,abs_of_pos hp,neg_mul,mul_div_cancel₀ _ hp.ne']

end BeyondFit
