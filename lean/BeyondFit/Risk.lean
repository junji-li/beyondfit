import BeyondFit.Base

/-! Risk of a known pair under a dominating measure. Events outside the
evaluation set can be assigned zero densities. The decision variable u
is the conditional probability of reporting label 1. -/
namespace BeyondFit
open MeasureTheory

noncomputable def err (b t u : ℝ) := if b < t then 1-u else u
noncomputable def mass (p q b c t : ℝ) :=
  if (b < t ∧ t ≤ c) ∨ (c < t ∧ t ≤ b) then min p q else 0

theorem mix_min (p q u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    min p q ≤ p*u+q*(1-u) := by
  have h := mul_le_mul_of_nonneg_right (min_le_left p q) hu
  have k := mul_le_mul_of_nonneg_right (min_le_right p q) (sub_nonneg.mpr hu')
  linarith

theorem paired_loss (p q b c t u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    mass p q b c t ≤ p*err b t u + q*err c t u := by
  obtain ⟨hu,hv⟩ := hu
  unfold mass err
  by_cases hb : b < t <;> by_cases hc : c < t
  · simp only [hb,hc,not_le.mpr hb,not_le.mpr hc, and_false, or_self, if_false, if_true]
    exact add_nonneg (mul_nonneg hp (sub_nonneg.mpr hv)) (mul_nonneg hq (sub_nonneg.mpr hv))
  · simp only [hb,hc,le_of_not_gt hc, and_self, true_or, if_true, if_false]
    rw [min_comm,add_comm]; exact mix_min q p u hu hv
  · simp only [hb,hc,le_of_not_gt hb, and_self, or_true, if_true, if_false]
    exact mix_min p q u hu hv
  · simp only [hb,hc,false_and,or_self,if_false]
    exact add_nonneg (mul_nonneg hp hu) (mul_nonneg hq hu)

noncomputable def best (p q b c t : ℝ) :=
  if p ≤ q then (if c < t then (1:ℝ) else 0) else (if b < t then 1 else 0)

theorem best_attains (p q b c t : ℝ) :
    mass p q b c t = p*err b t (best p q b c t) + q*err c t (best p q b c t) := by
  unfold mass err best
  rcases le_or_gt p q with h|h <;> by_cases hb : b < t <;> by_cases hc : c < t <;>
    simp [h, hb, hc, ← not_lt, min_def]

variable {Y : Type} [MeasurableSpace Y]

theorem worst_pair (μ : Measure Y) (p q b c t u : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hu : ∀ y, u y ∈ Set.Icc (0:ℝ) 1)
    (h₀ : Integrable (fun y => p y * err (b y) (t y) (u y)) μ)
    (h₁ : Integrable (fun y => q y * err (c y) (t y) (u y)) μ)
    (hm : Integrable (fun y => mass (p y) (q y) (b y) (c y) (t y)) μ) :
    (∫ y, mass (p y) (q y) (b y) (c y) (t y) ∂μ) / 2 ≤
    max (∫ y, p y * err (b y) (t y) (u y) ∂μ) (∫ y, q y * err (c y) (t y) (u y) ∂μ) := by
  have h := integral_mono hm (h₀.add h₁) (fun y => paired_loss _ _ _ _ _ _ (hp y) (hq y) (hu y))
  simp only [Pi.add_apply, integral_add h₀ h₁] at h
  exact le_trans (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
    (by generalize (∫ y, p y * err (b y) (t y) (u y) ∂μ) = a
        generalize (∫ y, q y * err (c y) (t y) (u y) ∂μ) = d
        linarith [le_max_left a d,le_max_right a d])

theorem bayes_attains (μ : Measure Y) (p q b c t : Y → ℝ)
    (h₀ : Integrable (fun y => p y * err (b y) (t y) (best (p y) (q y) (b y) (c y) (t y))) μ)
    (h₁ : Integrable (fun y => q y * err (c y) (t y) (best (p y) (q y) (b y) (c y) (t y))) μ) :
    ((∫ y, p y * err (b y) (t y) (best (p y) (q y) (b y) (c y) (t y)) ∂μ) +
     (∫ y, q y * err (c y) (t y) (best (p y) (q y) (b y) (c y) (t y)) ∂μ))/2 =
     (∫ y, mass (p y) (q y) (b y) (c y) (t y) ∂μ)/2 := by
  rw [← integral_add h₀ h₁]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  exact (best_attains _ _ _ _ _).symm

theorem abstain_cost (p q c u r : ℝ) (hu : 0 ≤ u) (hr : 0 ≤ r) (ht : u+r ≤ 1) :
    min (min p q) (c*(p+q)) ≤ p*u+q*(1-r-u)+c*(p+q)*r := by
  let m := min (min p q) (c*(p+q))
  have ha : m ≤ p := (min_le_left _ _).trans (min_le_left _ _)
  have hb : m ≤ q := (min_le_left _ _).trans (min_le_right _ _)
  have hc : m ≤ c*(p+q) := min_le_right _ _
  change m ≤ _
  linarith [mul_le_mul_of_nonneg_right ha hu, mul_le_mul_of_nonneg_right hb
    (by linarith : 0 ≤ 1-r-u),mul_le_mul_of_nonneg_right hc hr]

theorem hard_budget (M A R₀ R₁ budget : ℝ) (h : M ≤ R₀+R₁+A) (ha : A ≤ budget)
    (h₀ : 0 ≤ R₀) : max 0 (M-budget)/2 ≤ max R₀ R₁ := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), max_le_iff]
  constructor <;> linarith [le_max_left R₀ R₁,le_max_right R₀ R₁]

theorem selected (p q a b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) :
    min p q / max a b ≤ min (p/a) (q/b) ∧
    min (a/(a+b)*(p/a)) (b/(a+b)*(q/b)) = min p q/(a+b) := by
  constructor
  · rw [le_min_iff]
    exact ⟨div_le_div₀ hp (min_le_left _ _) ha (le_max_left _ _),
      div_le_div₀ hq (min_le_right _ _) hb (le_max_right _ _)⟩
  · have hs := add_pos ha hb
    rw [show a/(a+b)*(p/a) = p/(a+b) by field_simp,
        show b/(a+b)*(q/b) = q/(a+b) by field_simp]
    rcases le_total p q with h|h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hs.le)]
    · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hs.le)]

end BeyondFit
