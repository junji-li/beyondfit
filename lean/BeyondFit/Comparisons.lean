import BeyondFit.Anchor
import BeyondFit.Rules
import BeyondFit.Risk
namespace BeyondFit
open MeasureTheory Set
noncomputable section

/-- Realized fit at the population optimizer of the unit problem. -/
theorem unit_mse (g h x y z : ℝ) :
    unitFit g h x y z (unitSol g h x y z) =
      x^2*(1-moment 1 0.25 1)^2 + g*y^2*(1-moment g 0.25 1)^2 +
      h*z^2*(1-moment h 0.25 1)^2 := by
  simp only [unitFit,unitSol,candidate,show (0.15:ℝ)+0.1=0.25 by norm_num,
    (cube_exp _ _ _).1,(cube_exp _ _ _).2.1,(cube_exp _ _ _).2.2]
  unfold moment; ring

theorem O1_unit_improves :
    let p : ℝ := (0.25-0.0001)/(1-0.0001)
    let x := 0.6*√p
    let z := 0.6*√(1-p)
    let w := unitSol 0.25 0.0001 x 0 z
    let u := unitSol 0.25 0.0001 0 0.6 0
    √(unitFit 0.25 0.0001 x 0 z w) < √(unitFit 0.25 0.0001 0 0.6 0 u) := by
  intro p x z w u
  have a : x^2 = 0.36*p := by
    unfold x;rw [mul_pow,Real.sq_sqrt (by unfold p;norm_num)];ring
  have b : z^2 = 0.36*(1-p) := by
    unfold z;rw [mul_pow,Real.sq_sqrt (by unfold p;norm_num)];ring
  apply Real.sqrt_lt_sqrt (by unfold unitFit;positivity)
  unfold w u;rw [unit_mse,unit_mse,a,b];norm_num [moment,p]

def rejectLoss (p q c : ℝ) (a : ℝ × ℝ) :=
  p*a.1 + q*(1-a.2-a.1) + c*(p+q)*a.2

def chooseReject (p q c : ℝ) : ℝ × ℝ :=
  if c*(p+q) ≤ min p q then (0,1) else if p ≤ q then (1,0) else (0,0)

/-- On the measurable disagreement region J, u is the probability of
choosing the second label and r the probability of abstention. Outside
J the common label has zero loss. The factor one half is the prior. -/
theorem P4_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (J : Set Y) (p q : Y → ℝ) (c : ℝ) (hp : Measurable p) (hq : Measurable q)
    (ip : Integrable p μ) (iq : Integrable q μ) :
    let cost := fun (a : Y → ℝ × ℝ) y => rejectLoss (p y) (q y) c (a y)
    IsLeast {v : ℝ | ∃ a : Y → ℝ × ℝ, Measurable a ∧
      (∀ y, 0 ≤ (a y).1 ∧ 0 ≤ (a y).2 ∧ (a y).1 + (a y).2 ≤ 1) ∧
      Integrable (cost a) (μ.restrict J) ∧ (∫ y in J, cost a y ∂μ)/2 = v}
      ((∫ y in J, min (min (p y) (q y)) (c*(p y+q y)) ∂μ)/2) := by
  intro cost
  let a := fun y => chooseReject (p y) (q y) c
  have ma : Measurable a := measurable_const.ite
    (measurableSet_le (measurable_const.mul (hp.add hq)) (hp.min hq))
    (measurable_const.ite (measurableSet_le hp hq) measurable_const)
  have e : ∀ y, 0 ≤ (a y).1 ∧ 0 ≤ (a y).2 ∧ (a y).1+(a y).2 ≤ 1 ∧
      cost a y = min (min (p y) (q y)) (c*(p y+q y)) := by
    intro y
    by_cases h : c*(p y+q y) ≤ min (p y) (q y)
    · simp only [cost,a,rejectLoss,chooseReject,if_pos h,min_eq_right h];simp
    · rw [min_eq_left (le_of_not_ge h)]
      by_cases g : p y ≤ q y
      · simp only [cost,a,rejectLoss,chooseReject,if_neg h,if_pos g];simp [g]
      · simp only [cost,a,rejectLoss,chooseReject,if_neg h,if_neg g]
        simp [min_eq_right (le_of_not_ge g)]
  have i : Integrable (fun y => min (min (p y) (q y)) (c*(p y+q y))) (μ.restrict J) :=
    ((ip.inf iq).inf ((ip.add iq).const_mul c)).restrict
  constructor
  · refine ⟨a,ma,fun y => ⟨(e y).1,(e y).2.1,(e y).2.2.1⟩,?_,?_⟩
    · rw [show cost a = _ from funext fun y => (e y).2.2.2];exact i
    · simp_rw [(e _).2.2.2]
  · rintro v ⟨w,_,hw,iw,rfl⟩
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact integral_mono i iw (fun y => abstain_cost _ _ _ _ _ (hw y).1 (hw y).2.1 (hw y).2.2)

end
end BeyondFit
