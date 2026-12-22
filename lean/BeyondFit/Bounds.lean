import BeyondFit.FiniteLaw
namespace BeyondFit
open MeasureTheory Set
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem indicator_mass {A : Set Y} (ha : MeasurableSet A) :
    let G := A.indicator (fun _ => (1:ℝ))
    Integrable G μ ∧ (∫ y, G y ∂μ) = μ.real A := by
  classical
  intro G
  have mg : Measurable G := measurable_const.indicator ha
  have hg : ∀ y, G y ∈ Icc (0:ℝ) 1 := by intro y;by_cases h : y ∈ A <;> simp [G,h]
  refine ⟨unit_integrable μ mg hg,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun y => (hg y).1) mg.aestronglyMeasurable]
  have e : (fun y => ENNReal.ofReal (G y)) = A.indicator (fun _ => (1:ENNReal)) := by
    ext y;by_cases h : y ∈ A <;> simp [G,h]
  rw [e,lintegral_indicator_const ha,one_mul];rfl

theorem finite_risks_at (ρ : ℝ) (hρ : 0 ≤ ρ) {f v d : Y → ℝ} (hf : Measurable f) (hv : Measurable v)
    (hd : Measurable d) {A : Set (Y × ℝ)} (ha : MeasurableSet A)
    {B : Set Y} (hb : MeasurableSet B) (hβ : 1-beta4 ≤ μ.real B)
    (h : ∀ y ∈ B, 0.0605 ≤ f y ∧ |v y-f y| ≤ ρ ∧ |d y| ≤ ρ*64) :
    (1-beta4)/2 * max 0 (central - 2*(ρ*cap64)) ≤ coarseRisk μ (1/32) (1/64) f d A ∧
    signedRisk μ (1/32) (1/64) f v d ≤ beta4+ρ*cap64 := by
  classical
  let G := B.indicator (fun _ => (1:ℝ))
  obtain ⟨i,j⟩ := indicator_mass μ hb
  let L := max 0 (central - 2*(ρ*cap64))
  constructor
  · obtain ⟨p,ip⟩ := chance_equation μ hd.neg (mistake_ms (1/32) (1/64) hf ha)
    obtain ⟨q,iq⟩ := chance_equation μ hd (mistake_ms (1/32) (1/64) hf.neg ha)
    unfold coarseRisk
    rw [p,q]
    have g := integral_mono (i.mul_const L) (ip.add iq) (by
      intro y
      simp only [Pi.add_apply]
      by_cases e : y ∈ B
      · rw [indicator_of_mem e,one_mul]
        exact max_le (add_nonneg measureReal_nonneg measureReal_nonneg)
          (ref_slice_at ρ hf ha y (h y e).1 (h y e).2.2)
      · rw [indicator_of_notMem e,zero_mul]
        exact add_nonneg measureReal_nonneg measureReal_nonneg)
    simp only [Pi.add_apply,integral_mul_const,integral_add ip iq,j] at g
    have k := (mul_le_mul_of_nonneg_right hβ (show 0 ≤ L from le_max_left _ _)).trans g
    rw [div_mul_eq_mul_div]
    apply (div_le_div_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 2)).trans
    generalize (∫ y, condP (-d) _ y ∂μ) = x
    generalize (∫ y, condP d _ y ∂μ) = z
    linarith [le_max_left x z,le_max_right x z]
  · have bound : ∀ a b c : Y → ℝ, Measurable a → Measurable b → Measurable c →
        (∀ y ∈ B, |b y-a y| ≤ ρ) →
        chance μ c (mistake (1/32) (1/64) a (callAbove (1/32) (1/64) b)) ≤ beta4+ρ*cap64 := by
      intro a b c ma mb mc e
      obtain ⟨p,ip⟩ := chance_equation μ mc (mistake_ms (1/32) (1/64) ma (call_ms (1/32) (1/64) mb))
      rw [p]
      apply le_trans (integral_mono ip (((integrable_const (1:ℝ)).sub i).add
        (integrable_const (ρ*cap64))) ?_)
      · rw [integral_add' ((integrable_const (1:ℝ)).sub i) (integrable_const (ρ*cap64)),
          integral_sub' (integrable_const (1:ℝ)) i,integral_const,integral_const,probReal_univ,
          one_smul,one_smul,j]
        linarith
      · intro y
        simp only [Pi.add_apply,Pi.sub_apply]
        by_cases k : y ∈ B
        · rw [indicator_of_mem k,sub_self,zero_add];exact cap_slice_at ρ _ _ _ _ (e y k)
        · rw [indicator_of_notMem k,sub_zero]
          exact (show condP _ _ y ≤ 1 from measureReal_le_one).trans
            (le_add_of_nonneg_right (by unfold cap64;positivity))
    exact max_le (bound _ _ _ hf hv hd.neg (fun y e => (h y e).2.1))
      (bound _ _ _ hf.neg hv.neg hd (by
        intro y e;simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (f y) (v y)] using (h y e).2.1))

end BeyondFit
