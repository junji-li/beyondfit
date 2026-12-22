import BeyondFit.Training
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
variable (Z : Draw Y) (ε : ℕ → ℝ)

theorem T2 (h : Tendsto ε atTop (𝓝 0)) (r s : ℝ) (hs : 0 < s) :
    Guarantee μ r (fun _ => s) (truth Z ε) (plug Z ε) (standardized Z ε (fun _ => s))
      (Phi ((1/16-r)/s)-Phi (-r/s)) := by
  have M := training_ms Z ε (fun _ => s)
  apply T2_fixed _ _ _ _ hs (by norm_num) _ _ _ (fun n => (M n).1)
    (fun n => (M n).2.1) (fun n => (M n).2.2.1)
  intro y
  obtain ⟨a,b,c⟩ := training_limit Z ε h y
  refine ⟨a,b,?_⟩
  simpa only [standardized,zero_div] using c.div_const s

theorem T2_IID (hp : ∀ n, 0 < ε n) (h : Tendsto ε atTop (𝓝 0)) :
    Guarantee μ (1/32) (fun n => 3/2*ε n) (truth Z ε) (plug Z ε)
      (standardized Z ε (fun n => 3/2*ε n)) (2 * ∫ y, Phi (-|gradient Z y|) ∂μ) := by
  have M := training_ms Z ε (fun n => 3/2*ε n)
  apply T2_shrinking _ _ (1/16) (by norm_num) (by norm_num) _
    (fun n => mul_pos (by norm_num) (hp n)) (by simpa using h.const_mul (3/2))
    _ _ _ _ (M 0).2.2.2 (fun n => (M n).1) (fun n => (M n).2.1) (fun n => (M n).2.2.1)
  intro y
  obtain ⟨a,b,_⟩ := training_limit Z ε h y
  exact ⟨a,b,standardized_limit Z ε hp h y⟩

omit [IsProbabilityMeasure μ] in
theorem lower_limit (r : ℝ) (s : ℕ → ℝ) (f v d : ℕ → Y → ℝ) (c : ℝ)
    (h : Guarantee μ r s f v d c) (q : ℝ) (hq : q < c/2) :
    ∀ᶠ n in atTop, ∀ A : Set (Y × ℝ), MeasurableSet A →
      q < coarseRisk μ r (s n) (f n) (d n) A := by
  filter_upwards [(h.2.1.div_const 2).eventually_const_lt hq] with n hn
  intro A ha
  exact hn.trans_le ((h.2.2.2 (fun _ => A) (fun _ => ha)).1 n)

end BeyondFit
