import BeyondFit.Variation
namespace BeyondFit
open MeasureTheory Set
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

noncomputable def npMass (κ z : ℝ) := max 0 (Phi (z-κ) - (1-Phi z))

theorem C2_width (κ z d : ℝ) (hk : 0 ≤ κ) (hd : 0 ≤ d)
    (b c w : Y × ℝ → ℝ) (A B : Set (Y × ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : Phi z ≤ (experiment μ 0).real A) (hb : Phi z ≤ (experiment μ κ).real B)
    (gap : ∀ y, d ≤ c y - b y) (diam : ∀ y ∈ A ∩ B, c y - b y ≤ w y)
    (hn : ∀ y, 0 ≤ w y) (i : Integrable w (experiment μ 0)) (j : Integrable w (experiment μ κ)) :
    npMass κ z ≤ (experiment μ 0).real {y | d ≤ w y} ∧
    npMass κ z ≤ (experiment μ κ).real {y | d ≤ w y} ∧
    d * npMass κ z ≤ ∫ y, w y ∂(experiment μ 0) ∧
    d * npMass κ z ≤ ∫ y, w y ∂(experiment μ κ) := by
  let D := {y | d ≤ w y}
  obtain ⟨u,v⟩ := C2_lower μ κ z hk A B D hA hB ha hb
    (fun y hy => (gap y).trans (diam y hy))
  exact ⟨u,v,expected_width _ w D _ _ hd hn (fun _ h => h) i u,
    expected_width _ w D _ _ hd hn (fun _ h => h) j v⟩

theorem C2_interval (κ z d : ℝ) (hd : 0 < d)
    {b c : Y × ℝ → ℝ} (hb : Measurable b) (hc : Measurable c) (gap : ∀ y, d ≤ c y - b y) :
    ∃ L U : Y × ℝ → ℝ, Measurable L ∧ Measurable U ∧ (∀ y, L y ≤ U y) ∧
      Phi z ≤ (experiment μ 0).real {y | b y ∈ Icc (L y) (U y)} ∧
      Phi z ≤ (experiment μ κ).real {y | c y ∈ Icc (L y) (U y)} ∧
      (experiment μ 0).real {y | d ≤ U y-L y} = npMass κ z ∧
      (experiment μ κ).real {y | d ≤ U y-L y} = npMass κ z ∧
      (∀ y, U y-L y = 0 ∨ U y-L y = c y-b y) := by
  classical
  obtain ⟨A,B,hA,hB,hun,ha,hc',u,v⟩ := C2_attained μ κ z
  let L := A.piecewise b c
  let U := B.piecewise c b
  have e : ∀ y, L y ≤ U y ∧ (b y ∈ Icc (L y) (U y) ↔ y ∈ A) ∧
      (c y ∈ Icc (L y) (U y) ↔ y ∈ B) ∧ (d ≤ U y-L y ↔ y ∈ A ∩ B) ∧
      (U y-L y = 0 ∨ U y-L y = c y-b y) := by
    intro y
    have h : y ∈ A ∨ y ∈ B := show y ∈ A ∪ B from hun.symm ▸ mem_univ y
    have t : b y < c y := by linarith [gap y]
    by_cases a : y ∈ A <;> by_cases q : y ∈ B <;>
      simp [L,U,a,q,t.le,t.ne,t.ne',not_le.mpr t,not_le.mpr hd,gap y]; tauto
  refine ⟨L,U,hb.piecewise hA hc,hc.piecewise hB hb,fun y => (e y).1,?_,?_,?_,?_,
    fun y => (e y).2.2.2.2⟩
  · rwa [show {y | b y ∈ Icc (L y) (U y)} = A by ext y;exact (e y).2.1]
  · rwa [show {y | c y ∈ Icc (L y) (U y)} = B by ext y;exact (e y).2.2.1]
  · rw [show {y | d ≤ U y-L y} = A ∩ B by ext y;exact (e y).2.2.2.1];exact u
  · rw [show {y | d ≤ U y-L y} = A ∩ B by ext y;exact (e y).2.2.2.1];exact v

omit [IsProbabilityMeasure μ] in
theorem constant_gap_attains (w : Y → ℝ) (d : ℝ) (hd : 0 < d)
    (hw : Measurable w) (h : ∀ y, w y = 0 ∨ w y = d) :
    (∫ y, w y ∂μ) = d * μ.real {y | d ≤ w y} := by
  let A := {y | d ≤ w y}
  have ha : MeasurableSet A := measurableSet_le measurable_const hw
  have e : w = A.indicator (fun _ => d) := by
    ext y
    rcases h y with a|a <;> simp [A,indicator,a,not_le.mpr hd]
  change _ = d*μ.real A
  conv_lhs => rw [e]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun y =>
    by by_cases a : y ∈ A <;> simp [a,hd.le]) (measurable_const.indicator ha).aestronglyMeasurable]
  have k : (fun y => ENNReal.ofReal (A.indicator (fun _ => d) y)) =
      A.indicator (fun _ => ENNReal.ofReal d) := by
    ext y;by_cases a : y ∈ A <;> simp [a]
  rw [k,lintegral_indicator_const ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le];rfl

end BeyondFit
