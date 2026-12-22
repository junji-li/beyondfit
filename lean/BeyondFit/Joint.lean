import BeyondFit.PairRisk
import BeyondFit.Asymptotic
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

/-- Joint positive-report errors, uniformly over sequences of randomized
common-information rules. The floor also bounds the sum of errors. -/
def Guarantee (r : ℝ) (s : ℕ → ℝ) (f v d : ℕ → Y → ℝ) (c : ℝ) : Prop :=
  0 < c ∧
  Tendsto (fun n => ∫ y, floorRisk r (s n) (f n y) (d n y) ∂μ) atTop (𝓝 c) ∧
  Tendsto (fun n => signedRisk μ r (s n) (f n) (v n) (d n)) atTop (𝓝 0) ∧
  ∀ A : ℕ → Set (Y × ℝ), (∀ n, MeasurableSet (A n)) →
    (∀ n, (∫ y, floorRisk r (s n) (f n y) (d n y) ∂μ) / 2 ≤
      coarseRisk μ r (s n) (f n) (d n) (A n)) ∧
    ∀ᶠ n in atTop, signedRisk μ r (s n) (f n) (v n) (d n) <
      coarseRisk μ r (s n) (f n) (d n) (A n)

theorem guarantee_of_cdf (r : ℝ) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (f v d : ℕ → Y → ℝ) (hf : ∀ n, Measurable (f n)) (hv : ∀ n, Measurable (v n))
    (hd : ∀ n, Measurable (d n)) (L : Y → ℝ) (hl : Measurable L) (hp : ∀ y, 0 < L y)
    (ht : ∀ y, Tendsto (fun n => floorRisk r (s n) (f n y) (d n y)) atTop (𝓝 (L y)))
    (h₁ : ∀ y, ∃ a, Tendsto (fun n => Phi ((f n y-r)/s n-(-d n y))) atTop (𝓝 a) ∧
        Tendsto (fun n => Phi ((v n y-r)/s n-(-d n y))) atTop (𝓝 a))
    (h₂ : ∀ y, ∃ a, Tendsto (fun n => Phi ((-f n y-r)/s n-d n y)) atTop (𝓝 a) ∧
        Tendsto (fun n => Phi ((-v n y-r)/s n-d n y)) atTop (𝓝 a)) :
    Guarantee μ r s f v d (∫ y, L y ∂μ) := by
  have hu : ∀ y, L y ∈ Icc (0:ℝ) 1 := fun y =>
    isClosed_Icc.mem_of_tendsto (ht y) (Eventually.of_forall fun _ => floor_unit _ _ _ _)
  have hpos : 0 < ∫ y, L y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all μ fun y => (hp y).le)
      (unit_integrable μ hl hu)).mpr
    rw [show Function.support L = univ from eq_univ_of_forall fun y => (hp y).ne',measure_univ]
    exact zero_lt_one
  have ho := bounded_mean μ (fun n y => floorRisk r (s n) (f n y) (d n y)) L
    (fun n => floor_ms _ _ (hf n) (hd n)) (fun _ _ => floor_unit _ _ _ _) hl hu (ae_of_all μ ht)
  have he := (signed_vanish μ r s hs f v (-d) hf hv (fun n => (hd n).neg) h₁).max
    (signed_vanish μ r s hs (-f) (-v) d (fun n => (hf n).neg) (fun n => (hv n).neg) hd h₂)
  rw [max_self] at he
  refine ⟨hpos,ho,he,?_⟩
  intro A hA
  have e : ∀ n, (∫ y, floorRisk r (s n) (f n y) (d n y) ∂μ)/2 ≤
      coarseRisk μ r (s n) (f n) (d n) (A n) := by
    intro n
    have k := pair_lower μ r _ (hs n) (hf n) (hd n) (hA n)
    unfold coarseRisk
    exact (div_le_div_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 2)).trans (by
      generalize chance μ (-(d n)) _ = a
      generalize chance μ (d n) _ = b
      linarith [le_max_left a b,le_max_right a b])
  exact ⟨e,eventually_strict _ _ _ _ hpos ho he e⟩

theorem T2_fixed (r s b : ℝ) (hs : 0 < s) (hb : 0 < b) (f v d : ℕ → Y → ℝ)
    (hf : ∀ n, Measurable (f n)) (hv : ∀ n, Measurable (v n)) (hd : ∀ n, Measurable (d n))
    (t : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 b) ∧ Tendsto (fun n => v n y) atTop (𝓝 b) ∧
      Tendsto (fun n => d n y) atTop (𝓝 0)) :
    Guarantee μ r (fun _ => s) f v d (Phi ((b-r)/s)-Phi (-r/s)) := by
  have p := gaussian_positive 0 (-r/s) ((b-r)/s) (by gcongr;linarith)
  rw [normal_interval _ _ _ (by gcongr;linarith),sub_zero,sub_zero] at p
  have g : (∫ _ : Y, (Phi ((b-r)/s)-Phi (-r/s)) ∂μ) = Phi ((b-r)/s)-Phi (-r/s) := by
    rw [integral_const,probReal_univ,one_smul]
  rw [← g]
  apply guarantee_of_cdf μ r _ (fun _ => hs) f v d hf hv hd _ measurable_const (fun _ => p)
  · intro y
    obtain ⟨a,_,c⟩ := t y
    have h : Continuous (fun x : ℝ × ℝ => floorRisk r s x.1 x.2) := by
      have := Phi_continuous
      unfold floorRisk;fun_prop
    have k := (h.tendsto (b,0)).comp (a.prodMk_nhds c)
    simpa only [Function.comp_def,floorRisk,abs_zero,neg_zero,Phi_zero,add_zero,
      show (1:ℝ)-2*(1/2)=0 by norm_num,sub_zero,max_eq_right p.le] using k
  · intro y
    obtain ⟨a,b',c⟩ := t y
    exact ⟨_,(Phi_continuous.tendsto _).comp (((a.sub_const r).div_const s).sub c.neg),
      (Phi_continuous.tendsto _).comp (((b'.sub_const r).div_const s).sub c.neg)⟩
  · intro y
    obtain ⟨a,b',c⟩ := t y
    exact ⟨_,(Phi_continuous.tendsto _).comp (((a.neg.sub_const r).div_const s).sub c),
      (Phi_continuous.tendsto _).comp (((b'.neg.sub_const r).div_const s).sub c)⟩

end BeyondFit
