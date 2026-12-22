import BeyondFit.SelectedBox
import BeyondFit.Known
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

/-- In the dangerous world L is the lower endpoint. In the safe world
-L is the upper endpoint after reflection. Use the theorem with the
corresponding offset in each world. Equality is treated as failure. -/
theorem selected_endpoint (m L : ℕ → Y → ℝ) (hm : ∀ n, Measurable (m n))
    (hl : ∀ n, Measurable (L n)) (h : ∀ y, Tendsto (fun n => m n y) atTop (𝓝 0))
    {r s j k b Γ : ℝ} (hs : 0 < s) (hj : 0 < j) (hk : j < k) (hb : k < b-Γ)
    (t : ∀ y, Tendsto (fun n => L n y) atTop (𝓝 (b-Γ))) :
    let J : Set (Y × ℝ) := Prod.snd ⁻¹' Icc ((j-r)/s) ((k-r)/s)
    let E := fun n => {p : Y × ℝ | L n p.1 ≤ r+s*p.2 ∨ r+s*p.2 ≤ -L n p.1}
    Tendsto (fun n => chance μ (m n) (E n ∩ J)/chance μ (m n) J) atTop (𝓝 0) := by
  intro J E
  apply selected_failure μ m hm h (measurableSet_Icc.preimage measurable_snd)
    (chosen_prob μ _ _ (by gcongr)).1 (fun n => {y | L n y ≤ k})
    (fun n => measurableSet_le (hl n) measurable_const)
    (fun y => ((t y).eventually_const_lt hb).mono (fun _ e => not_le.mpr e))
  rintro n p ⟨e,a,c⟩
  change L n p.1 ≤ k
  have x := (div_le_iff₀ hs).mp a
  have z := (le_div_iff₀ hs).mp c
  rcases e with e|e <;> nlinarith

omit [IsProbabilityMeasure μ] in
theorem marginal_box (z : ℝ) {X : Y → ℝ} (h : MeasurePreserving X μ (normal 0)) :
    μ.real {y | z < |X y|} ≤ 2*(1-Phi z) := by
  have e : MeasurableSet {x : ℝ | z < |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  rw [← Phi_symm]
  exact (h.measureReal_preimage e.nullMeasurableSet).trans_le (normal_tail z)

theorem D1_box (α : ℝ) (ha : 0 < α) (hb : α < 1) {D X Q : Y → ℝ}
    (hd : MeasurePreserving D μ (normal 0)) (hx : MeasurePreserving X μ (normal 0))
    (hq : MeasurePreserving Q μ (normal 0)) :
    ∃ z, Phi z = 1-α/6 ∧ μ.real {y | z < |D y| ∨ z < |X y| ∨ z < |Q y|} ≤ α := by
  obtain ⟨z,e⟩ := quantile_exists (α/6) (by positivity) (by linarith)
  refine ⟨z,e,?_⟩
  have k : 2*(1-Phi z) ≤ α/3 := by linarith
  apply union_three μ _ _ _ _ α _ ((marginal_box μ z hd).trans k)
    ((marginal_box μ z hx).trans k) ((marginal_box μ z hq).trans k)
  rintro y (a|b|c)
  · exact Or.inl (Or.inl a)
  · exact Or.inl (Or.inr b)
  · exact Or.inr c

/-- The pair (u,r) denotes the probabilities of action one and rejection. -/
noncomputable def action (p c : ℝ) : ℝ × ℝ :=
  if c ≤ min p (1-p) then (0,1) else if p ≤ 1-p then (0,0) else (1,0)

theorem P4 {p : Y → ℝ} (hp : Measurable p) (c : ℝ) :
    Measurable (fun y => action (p y) c) ∧
    ∀ y, let a := action (p y) c
         0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1+a.2 ≤ 1 ∧
         (1-p y)*a.1+p y*(1-a.2-a.1)+c*a.2 = min (min (p y) (1-p y)) c := by
  constructor
  · unfold action
    exact measurable_const.ite (measurableSet_le measurable_const
      (hp.min (measurable_const.sub hp))) (measurable_const.ite
        (measurableSet_le hp (measurable_const.sub hp)) measurable_const)
  · intro y
    by_cases a : c ≤ min (p y) (1-p y)
    · simp [action,a]
    · rw [min_eq_left (le_of_not_ge a)]
      by_cases b : p y ≤ 1-p y
      · simp only [action,if_neg a,if_pos b];simp [b]
      · simp only [action,if_neg a,if_neg b];simp [min_eq_right (le_of_not_ge b)]

end BeyondFit
