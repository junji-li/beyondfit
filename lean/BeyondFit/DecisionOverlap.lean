import BeyondFit.Binary
namespace BeyondFit
open MeasureTheory Set

theorem T3_risk {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]
    (B : Block Y) (C : Block W) (κ s : ℝ) (hk : 0 ≤ κ) (hs : 0 < s)
    {b c u : Y → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hu : Measurable u) (h : ∀ y, b y ≤ c y) :
    let P := trainingWorld B C (-(κ/2))
    let Q := trainingWorld B C (κ/2)
    let report := fun p : Y × W => (b p.1+c p.1)/2+u p.1+s*C.coord p.2
    let U := {p | b p.1 < report p}
    let V := {p | c p.1 < report p}
    let O := Real.exp (-(κ^2)/8) * ∫ y, Real.exp (-κ*|B.coord y|/2) *
      psi s ((c y-b y)/2) (u y) ∂(B.law 0)
    (∀ A, O ≤ P.real (wrong A U) + Q.real (wrong A V) ∧
      O/2 ≤ max (P.real (wrong A U)) (Q.real (wrong A V))) ∧
    ∃ A, MeasurableSet A ∧ (P.real (wrong A U)+Q.real (wrong A V))/2 = O/2 := by
  intro P Q report U V O
  have p : IsProbabilityMeasure P := by unfold P trainingWorld;infer_instance
  have q : IsProbabilityMeasure Q := by unfold Q trainingWorld;infer_instance
  have z := C.proj.measurable
  have t : Measurable report := by unfold report;fun_prop
  have m : MeasurableSet U := measurableSet_lt (hb.comp measurable_fst) t
  have n : MeasurableSet V := measurableSet_lt (hc.comp measurable_fst) t
  have e : wrong U V = panelDispute C s b c u := by
    ext x
    change ((b x.1 < report x ∧ ¬c x.1 < report x) ∨
      (c x.1 < report x ∧ ¬ b x.1 < report x)) ↔ (b x.1 < report x ∧ report x ≤ c x.1)
    rw [not_lt,not_lt]
    exact or_iff_left (fun g => not_lt.mpr (g.2.trans (h _)) g.1)
  have g : (P ⊓ Q).real (wrong U V) = O := by
    rw [e];exact T3_cells B C κ s hk hs hb hc hu h
  constructor
  · intro A
    have i := g.ge.trans (P3_lower P Q A U V)
    exact ⟨i,by linarith [le_max_left (P.real (wrong A U)) (Q.real (wrong A V)),
      le_max_right (P.real (wrong A U)) (Q.real (wrong A V))]⟩
  · obtain ⟨A,ha,j⟩ := panel_bayes B C κ U V m n
    exact ⟨A,ha,congrArg (·/2) (j.trans g)⟩

end BeyondFit
