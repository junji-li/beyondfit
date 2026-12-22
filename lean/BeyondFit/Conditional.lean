import BeyondFit.Finite
import BeyondFit.Coverage

/-! T2. The common space here includes an auxiliary randomization seed.
The same reporting set A is used under both conditional laws. -/
namespace BeyondFit
open MeasureTheory
variable {Y : Type} [MeasurableSpace Y]

theorem conditional_coarse (μ P Q : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : Y → ℝ) (A : Set Y) (f M : ℝ) (hf : 0.0605 ≤ f)
    (hP : ∀ E, μ.real E - P.real E ≤ 0.004*M)
    (hQ : ∀ E, μ.real E - Q.real E ≤ 0.004*M) :
    μ.real {y | 0 < t y ∧ t y ≤ 0.0605} - 2*(0.004*M) ≤
      P.real {y | 0 < t y ∧ ¬(y ∈ A ↔ f < t y)} +
      Q.real {y | 0 < t y ∧ ¬(y ∈ A ↔ -f < t y)} := by
  let E := {y | 0 < t y ∧ ¬(y ∈ A ↔ f < t y)}
  let F := {y | 0 < t y ∧ ¬(y ∈ A ↔ -f < t y)}
  have sub : {y | 0 < t y ∧ t y ≤ 0.0605} ⊆ E ∪ F := by
    rintro y ⟨h,k⟩
    by_cases a : y ∈ A
    · exact Or.inl ⟨h,fun e => (not_lt.mpr (k.trans hf)) (e.mp a)⟩
    · exact Or.inr ⟨h,fun e => a (e.mpr (by linarith))⟩
  change _ ≤ P.real E + Q.real F
  linarith [measureReal_mono (μ := μ) sub,measureReal_union_le (μ := μ) E F,hP E,hQ F]

theorem conditional_signed (P : Measure Y) [IsProbabilityMeasure P] (t : Y → ℝ)
    (b v M : ℝ) (hM : 0 ≤ M)
    (cap : ∀ l u : ℝ, l ≤ u → P.real {y | l < t y ∧ t y ≤ u} ≤ M*(u-l))
    (e : |v-b| ≤ 0.004) :
    P.real {y | 0 < t y ∧ ¬(v < t y ↔ b < t y)} ≤ 0.004*M := by
  have h : {y | 0 < t y ∧ ¬(v < t y ↔ b < t y)} ⊆
      {y | min v b < t y ∧ t y ≤ max v b} :=
    fun y hy => error_window v b _ hy.2
  apply (measureReal_mono (μ := P) h).trans
  apply (cap _ _ ((min_le_left v b).trans (le_max_left _ _))).trans
  rw [mul_comm (0.004:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hM
  rcases le_total v b with k|k
  · rw [min_eq_left k,max_eq_right k]; exact (abs_sub_le_iff.mp e).2
  · rw [min_eq_right k,max_eq_left k]; exact (abs_sub_le_iff.mp e).1

/-- At the fixed positive-ridge benchmark, the conditional risk inequalities
follow from the location-family modulus and concentration bound. -/
theorem fixed_experiment (μ P Q : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : Y → ℝ) (A : Set Y) (D X Z M : ℝ) (hM : 0 ≤ M)
    (hd : |D-1| ≤ 0.002) (hx : |X-0.5| ≤ 0.002) (hz : |Z-0.5| ≤ 0.002)
    (hTV : ∀ E, max (μ.real E - P.real E) (μ.real E - Q.real E) ≤
      |forecast D X Z (fit D X 2) (fit D Z 2)-3/16| * M)
    (cap : ∀ l u : ℝ, l ≤ u → max (P.real {y | l < t y ∧ t y ≤ u})
      (Q.real {y | l < t y ∧ t y ≤ u}) ≤ M*(u-l)) :
    let f := visible 1 0.5 0.5 (fit D X 2) (fit D Z 2)
    let v := visible D X Z (fit D X 2) (fit D Z 2)
    μ.real {y | 0 < t y ∧ t y ≤ 0.0605} - 2*(0.004*M) ≤
      P.real {y | 0 < t y ∧ ¬(y ∈ A ↔ f < t y)} +
      Q.real {y | 0 < t y ∧ ¬(y ∈ A ↔ -f < t y)} ∧
    P.real {y | 0 < t y ∧ ¬(v < t y ↔ f < t y)} ≤ 0.004*M ∧
    Q.real {y | 0 < t y ∧ ¬(-v < t y ↔ -f < t y)} ≤ 0.004*M := by
  obtain ⟨a,b,c⟩ := good_box D X Z hd hx hz
  have h := fun E => (hTV E).trans (mul_le_mul_of_nonneg_right a hM)
  refine ⟨conditional_coarse μ P Q t A _ M b (fun E => (max_le_iff.mp (h E)).1)
    (fun E => (max_le_iff.mp (h E)).2), conditional_signed P t _ _ M hM
    (fun l u k => (max_le_iff.mp (cap l u k)).1) c, conditional_signed Q t _ _ M hM
    (fun l u k => (max_le_iff.mp (cap l u k)).2) ?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact c

end BeyondFit
