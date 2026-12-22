import BeyondFit.Weak
import BeyondFit.Risk

/-! C.1. Integrate out a postperiod innovation with a known CDF. The
outer measure is the midpoint law of the training data. -/
namespace BeyondFit
open MeasureTheory

theorem cdf_window (ν : Measure ℝ) [IsProbabilityMeasure ν] (Φ : ℝ → ℝ) (s b c u : ℝ)
    (hν : ∀ x, ν.real (Set.Iic x) = Φ (x/s)) (h : b ≤ c) :
    ν.real {e | b < (b+c)/2 + u + e ∧ (b+c)/2 + u + e ≤ c} =
    Φ (((c-b)/2-u)/s)-Φ ((-(c-b)/2-u)/s) := by
  have e : {e | b < (b+c)/2 + u + e ∧ (b+c)/2 + u + e ≤ c} =
      Set.Iic ((c-b)/2-u) \ Set.Iic (-(c-b)/2-u) := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_Iic, Set.mem_ofPred_eq,not_le]
    constructor <;> rintro ⟨p,q⟩ <;> constructor <;> linarith
  rw [e,measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,hν,hν]

theorem midpoint_integral {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (Φ : ℝ → ℝ) (s κ : ℝ)
    (b c u Z : Y → ℝ) (hk : 0 ≤ κ) (hν : ∀ x, ν.real (Set.Iic x) = Φ (x/s))
    (h : ∀ y, b y ≤ c y) :
    (∫ y, min (Real.exp (-((Z y+κ/2)^2)/2) / Real.exp (-((Z y)^2)/2))
        (Real.exp (-((Z y-κ/2)^2)/2) / Real.exp (-((Z y)^2)/2)) *
        ν.real {e | b y < (b y+c y)/2 + u y + e ∧ (b y+c y)/2 + u y + e ≤ c y} ∂μ) =
      Real.exp (-(κ^2)/8) * ∫ y, Real.exp (-κ*|Z y|/2) *
      (Φ (((c y-b y)/2-u y)/s)-Φ ((-(c y-b y)/2-u y)/s)) ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [midpoint_ratio _ _ hk, cdf_window ν Φ s _ _ _ hν (h y),mul_assoc]

theorem randomized_rejection (p q r u : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (ht : u+r ≤ 1) :
    min p q ≤ p*u+q*(1-r-u)+p*r ∧ 0 ≤ p*r := by
  have e := mul_le_mul_of_nonneg_right (min_le_left p q) (add_nonneg hu hr)
  have f := mul_le_mul_of_nonneg_right (min_le_right p q) (by linarith : 0 ≤ 1-r-u)
  exact ⟨by linarith,mul_nonneg hp hr⟩

theorem rejection_attains (p q c : ℝ) :
    ∃ u r : ℝ, 0 ≤ u ∧ 0 ≤ r ∧ u+r ≤ 1 ∧
      p*u+q*(1-r-u)+c*(p+q)*r = min (min p q) (c*(p+q)) := by
  rcases le_total (min p q) (c*(p+q)) with h|h
  · rw [min_eq_left h]
    rcases le_total p q with k|k
    · exact ⟨1,0,zero_le_one,le_rfl,by norm_num,by simp [min_eq_left k]⟩
    · exact ⟨0,0,le_rfl,le_rfl,by norm_num,by simp [min_eq_right k]⟩
  · rw [min_eq_right h]
    exact ⟨0,1,le_rfl,zero_le_one,by norm_num,by simp⟩

theorem reject_integrated {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (p q r u : Y → ℝ) (a : ℝ) (hp : ∀ y, 0 ≤ p y) (hu : ∀ y, 0 ≤ u y)
    (hr : ∀ y, 0 ≤ r y) (ht : ∀ y, u y+r y ≤ 1)
    (hm : Integrable (fun y => min (p y) (q y)) μ)
    (h₀ : Integrable (fun y => p y*u y) μ)
    (h₁ : Integrable (fun y => q y*(1-r y-u y)) μ)
    (hi : Integrable (fun y => p y*r y) μ)
    (ha : (∫ y, p y*r y ∂μ) ≤ a) :
    max 0 ((∫ y, min (p y) (q y) ∂μ)-a)/2 ≤
      max (∫ y, p y*u y ∂μ) (∫ y, q y*(1-r y-u y) ∂μ) := by
  have he := integral_mono hm ((h₀.add h₁).add hi)
    (fun y => (randomized_rejection _ _ _ _ (hp y) (hr y) (hu y) (ht y)).1)
  rw [integral_add' (h₀.add h₁) hi,integral_add' h₀ h₁] at he
  exact hard_budget _ _ _ _ _ he ha (integral_nonneg fun y => mul_nonneg (hp y) (hu y))

end BeyondFit
