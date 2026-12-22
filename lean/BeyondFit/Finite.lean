import BeyondFit.RankOne
import BeyondFit.Risk

/-! Finite T2 at the paper's specified radius 4ε = .002. All decimals in
the Lean file are exact rationals. Gaussian probability inputs are isolated. -/
namespace BeyondFit
open MeasureTheory

theorem anchor :
    fit 1 (1/2) 2 = 1/4 ∧ forecast 1 (1/2) (1/2) (1/4) (1/4) = 3/16 ∧
    visible 1 (1/2) (1/2) (1/4) (1/4) = 1/16 ∧
    (1:ℝ)/32-1/16 = -1/32 ∧ (1:ℝ)/32+1/16 = 3/32 := by
  norm_num [fit,clip,forecast,visible]

theorem fit_box (D X : ℝ) (hd : |D-1| ≤ 0.002) (hx : |X-0.5| ≤ 0.002) :
    |fit D X 2-0.25| ≤ 0.001001 ∧ |fit D X 2| ≤ 0.255 := by
  obtain ⟨l,u⟩ := abs_le.mp hd
  obtain ⟨a,b⟩ := abs_le.mp hx
  have den : 0 < D^2+(2:ℝ)/2 := by positivity
  have d : 0 ≤ D := by linarith
  have e : 0 ≤ (D-1)^2 := sq_nonneg _
  have s : (D-1)^2 ≤ 0.002^2 := by nlinarith
  have lo : (0.25-0.001001) ≤ D*X/(D^2+2/2) := by
    rw [le_div_iff₀ den]
    nlinarith [mul_le_mul_of_nonneg_left a d, sq_nonneg D]
  have hi : D*X/(D^2+2/2) ≤ (0.25+0.001001) := by
    rw [div_le_iff₀ den]
    nlinarith [mul_le_mul_of_nonneg_left b d, sq_nonneg D]
  have k : D*X/(D^2+2/2) ≤ 1 := by linarith
  have j : -1 ≤ D*X/(D^2+2/2) := by linarith
  rw [fit,clip,min_eq_right k,max_eq_right j]
  simp only [abs_le]; constructor <;> constructor <;> linarith

theorem product_bound {a b A B : ℝ} (h : |a| ≤ A) (k : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem forecast_box (D X Q a l : ℝ)
    (hd : |D-1| ≤ 0.002) (hx : |X-0.5| ≤ 0.002) (hq : |Q-0.5| ≤ 0.002)
    (ha : |a-0.25| ≤ 0.001001 ∧ |a| ≤ 0.255)
    (hl : |l-0.25| ≤ 0.001001 ∧ |l| ≤ 0.255) :
    |forecast D X Q a l-3/16| ≤ 0.004 ∧ |visible 1 0.5 0.5 a l-1/16| ≤ 0.002 ∧
    |visible D X Q a l - visible 1 0.5 0.5 a l| ≤ 0.004 := by
  have da := abs_le.mp ha.1
  have dl := abs_le.mp hl.1
  have p := abs_le.mp (product_bound ha.2 hq)
  have q := abs_le.mp (product_bound hl.2 hx)
  have r := abs_le.mp (product_bound hd (product_bound ha.2 hl.2))
  have z := abs_le.mp (product_bound ha.1 hl.1)
  have dd := abs_le.mp hd
  have dx := abs_le.mp hx
  have dq := abs_le.mp hq
  have xx := abs_le.mp (product_bound hx hq)
  have dp : 0 < D := by linarith
  have e : |X*Q/D - 0.25| ≤ 0.00255 := by
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add,div_le_iff₀ dp]; linarith
    · rw [sub_le_comm,le_div_iff₀ dp]; linarith
  have f := abs_le.mp e
  rw [prediction_gap _ _ _ _ _ dp.ne',prediction_gap 1 _ _ _ _ one_ne_zero]
  unfold forecast
  simp only [abs_le,div_one]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem good_box (D X Q : ℝ)
    (hd : |D-1| ≤ 0.002) (hx : |X-0.5| ≤ 0.002) (hq : |Q-0.5| ≤ 0.002) :
    let a := fit D X 2
    let l := fit D Q 2
    |forecast D X Q a l-3/16| ≤ 0.004 ∧ 0.0605 ≤ visible 1 0.5 0.5 a l ∧
    |visible D X Q a l - visible 1 0.5 0.5 a l| ≤ 0.004 := by
  obtain ⟨p,q,r⟩ := forecast_box D X Q _ _ hd hx hq (fit_box D X hd hx) (fit_box D Q hd hq)
  exact ⟨p,by linarith [(abs_le.mp q).1],r⟩

theorem reflected_dispute (f t p q : ℝ) (hf : 0.0605 ≤ f) (ht : 0 < t)
    (h : t ≤ 0.0605) : mass p q f (-f) t = min p q := by
  unfold mass
  exact if_pos (Or.inr ⟨by linarith,by linarith⟩)

theorem error_window (b v t : ℝ) (he : ¬(b < t ↔ v < t)) :
    min b v < t ∧ t ≤ max b v := by
  rw [min_lt_iff,le_max_iff]
  by_cases h : b < t
  · have k : ¬ v < t := fun hv => he (iff_of_true h hv)
    exact ⟨Or.inl h,Or.inr (le_of_not_gt k)⟩
  · have k : v < t := by by_contra g; exact he (iff_of_false h g)
    exact ⟨Or.inr k, Or.inl (le_of_not_gt h)⟩

/-- A common reference law with shift error at most v on [0,1]-valued
tests. The two costs use the same randomized function on the common interval. -/
theorem reference_overlap (a b r s P v : ℝ) (h : r+s=P)
    (ha : r-a ≤ v) (hb : s-b ≤ v) : P-2*v ≤ a+b := by linarith

/-- Integrate the conditional bounds and pay at most one on the bad set. -/
theorem finite_gap {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (g r₀ r₁ s : Y → ℝ) (β P M : ℝ)
    (hb : β ≤ 0.00019002746) (hc : 0.9466465662 ≤ P) (hd : M ≤ 25.53230595)
    (hg : ∀ y, 0 ≤ g y) (hprob : 1-β ≤ ∫ y, g y ∂μ)
    (hcoarse : ∀ y, g y*(P-2*(0.004*M)) ≤ r₀ y+r₁ y)
    (hsigned : ∀ y, s y ≤ 1-g y+0.004*M)
    (i : Integrable g μ) (i₀ : Integrable r₀ μ) (i₁ : Integrable r₁ μ) (j : Integrable s μ) :
    let R := max (∫ y, r₀ y ∂μ) (∫ y, r₁ y ∂μ)
    let S := ∫ y, s y ∂μ
    0.37112352 ≤ R ∧ S ≤ 0.10231926 ∧ 0.2688 < R-S := by
  have c := integral_mono (i.mul_const (P-2*(0.004*M))) (i₀.add i₁) hcoarse
  simp only [Pi.add_apply, integral_mul_const,integral_add i₀ i₁] at c
  have e := integral_mono j (((integrable_const (1:ℝ)).sub i).add
    (integrable_const (0.004*M))) hsigned
  rw [integral_add' ((integrable_const (1:ℝ)).sub i)
    (integrable_const (0.004*M)),integral_sub' (integrable_const (1:ℝ)) i,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at e
  have lower := mul_le_mul (show (1:ℝ)-0.00019002746 ≤ ∫ y, g y ∂μ by linarith)
    (show (0.9466465662:ℝ)-2*(0.004*25.53230595) ≤ P-2*(0.004*M) by linarith)
    (by norm_num) (integral_nonneg hg)
  dsimp only
  have h₀ := le_max_left (∫ y, r₀ y ∂μ) (∫ y, r₁ y ∂μ)
  have h₁ := le_max_right (∫ y, r₀ y ∂μ) (∫ y, r₁ y ∂μ)
  refine ⟨?_,?_,?_⟩ <;> linarith

end BeyondFit
