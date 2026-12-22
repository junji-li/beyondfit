import BeyondFit.Angle
import BeyondFit.Raw
namespace BeyondFit
open MeasureTheory Set Real Filter Topology

noncomputable def qStar := 1/2 - π⁻¹ * arctan (root217/48)

theorem half_overlap : (∫ x, Phi (-|gradient cellsDraw x|) ∂gauss₃) = qStar := by
  rw [gradient_mean,angular_integral _ (by have := root217_pos;positivity),qStar]

theorem T2_IID_raw (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (h : Tendsto ε atTop (𝓝 0)) :
    Guarantee gauss₃ (1/32) (fun n => 3/2*ε n) (truth cellsDraw ε) (plug cellsDraw ε)
      (standardized cellsDraw ε (fun n => 3/2*ε n)) (2*qStar) := by
  rw [← half_overlap]
  exact T2_IID _ _ _ hp h

/-- Pull back every decision or error event to nine independent cell
errors, including the reflected preperiod coordinate in world minus. -/
theorem raw_probability (m : Triple ℝ → ℝ) (hm : Measurable m) (A : Set (Triple ℝ × ℝ))
    (ha : MeasurableSet A) :
    let shift := fun p : Triple ℝ × ℝ => (p.1,p.2+m p.1)
    let flip := fun p : Triple ℝ × ℝ => ((p.1.1,-p.1.2.1,p.1.2.2),p.2)
    chance gauss₃ m A = rawCells.real ((shift ∘ cellMap) ⁻¹' A) ∧
    chance gauss₃ m A = rawCells.real ((shift ∘ flip ∘ cellMap) ⁻¹' A) := by
  intro shift flip
  have hr : MeasurePreserving (fun z : ℝ => -z) std std := by
    simpa only [zero_sub] using reverse_normal 0
  have hp : MeasurePreserving flip (gauss₃.prod std) (gauss₃.prod std) :=
    ((MeasurePreserving.id std).prod (hr.prod (MeasurePreserving.id std))).prod
      (MeasurePreserving.id std)
  have ms : Measurable shift := by unfold shift;fun_prop
  have e := (ha.preimage ms).nullMeasurableSet (μ:=gauss₃.prod std)
  exact ⟨(iid_cells.measureReal_preimage e).symm, ((hp.comp iid_cells).measureReal_preimage e).symm⟩

theorem safe_budget (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (h : Tendsto ε atTop (𝓝 0))
    (ξ δ : ℝ) (hδ : 0 < δ) :
    let s := fun n => 3/2*ε n
    let f := truth cellsDraw ε
    let d := standardized cellsDraw ε s
    ∀ᶠ n in atTop, ∀ A : Set (Triple ℝ × ℝ), MeasurableSet A →
      chance gauss₃ (-(d n)) (mistake (1/32) (s n) (f n) A) ≤ ξ →
      1-chance gauss₃ (d n) (mistake (1/32) (s n) (-(f n)) A) ≤ 1-2*qStar+ξ+δ := by
  intro s f d
  have t := (T2_IID_raw ε hp h).2.1
  filter_upwards [t.eventually_const_lt (show 2*qStar-δ < 2*qStar by linarith)] with n hn
  intro A hA hξ
  have m := training_ms cellsDraw ε s n
  have g := pair_lower gauss₃ (1/32) (s n) (by unfold s; exact mul_pos (by norm_num) (hp n))
    m.1 m.2.2.1 hA
  have z : 2*qStar-δ < chance gauss₃ (-(d n)) (mistake (1/32) (s n) (f n) A) +
      chance gauss₃ (d n) (mistake (1/32) (s n) (-(f n)) A) := hn.trans_le g
  linarith

end BeyondFit
