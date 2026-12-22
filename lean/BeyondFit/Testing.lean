import BeyondFit.Coverage
import BeyondFit.Weak

/-! Two-point testing in measure form. The LR inequalities are only needed
on subsets of the upper critical region and its complement. -/
namespace BeyondFit
open MeasureTheory
variable {Y : Type} [MeasurableSpace Y]

theorem lr_transfer (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A H : Set Y) (k : ℝ) (hk : 0 < k) (hA : MeasurableSet A) (hH : MeasurableSet H)
    (upper : ∀ S ⊆ H, k*P.real S ≤ Q.real S)
    (lower : ∀ S ⊆ Hᶜ, Q.real S ≤ k*P.real S)
    (h : Q.real H ≤ Q.real A) : P.real H ≤ P.real A := by
  have e := upper (H \ A) (fun _ hx => hx.1)
  have f := lower (A \ H) (fun _ hx => hx.2)
  have de := measureReal_inter_add_sdiff (μ := P) (s := H) hA
  have df := measureReal_inter_add_sdiff (μ := P) (s := A) hH
  have ge := measureReal_inter_add_sdiff (μ := Q) (s := H) hA
  have gf := measureReal_inter_add_sdiff (μ := Q) (s := A) hH
  rw [Set.inter_comm] at de ge
  have w : k*P.real (H \ A) ≤ k*P.real (A \ H) := by linarith
  linarith [(mul_le_mul_iff_right₀ hk).mp w]

theorem known_pair_lower (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A B D H : Set Y) (k α β : ℝ) (hk : 0 < k) (hB : MeasurableSet B) (hH : MeasurableSet H)
    (upper : ∀ S ⊆ H, k*P.real S ≤ Q.real S)
    (lower : ∀ S ⊆ Hᶜ, Q.real S ≤ k*P.real S)
    (h₀ : P.real Aᶜ ≤ α) (h₁ : 1-α ≤ Q.real B)
    (hcrit : Q.real H = 1-α) (hβ : P.real H = β) (sub : A ∩ B ⊆ D) :
    max 0 (β-α) ≤ P.real D := by
  have hb := lr_transfer P Q B H k hk hB hH upper lower (hcrit.trans_le h₁)
  exact sharp_intersection P A B D α β h₀ (hβ.symm.trans_le hb) sub

theorem nearest_lower (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (b c x : Y → ℝ) (d e : ℝ) (hd : ∀ y, d ≤ c y - b y)
    (test : ∀ A : Set Y, e ≤ max (P.real A) (Q.real Aᶜ)) :
    e ≤ max (P.real {y | d/2 ≤ |x y-b y|}) (Q.real {y | d/2 ≤ |x y-c y|}) := by
  let A := {y | |x y-c y| < |x y-b y|}
  apply (test A).trans
  apply max_le_max
  · refine measureReal_mono ?_
    intro y hy
    exact le_of_not_gt fun h => (not_lt.mpr ((nearest _ _ _ _ (hd y)).1 h).le) hy
  · refine measureReal_mono ?_
    intro y hy
    exact le_of_not_gt fun h => hy ((nearest _ _ _ _ (hd y)).2 h)

theorem zero_effect_lower (P ν : Measure Y) [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (C L U : Set Y) (a tail : ℝ)
    (hU : 1/2-a ≤ P.real U) (hL : P.real L ≤ tail) (h : U ⊆ C ∪ L)
    (hc : MeasurableSet C) (dom : ν.real Cᶜ ≤ P.real Cᶜ) :
    max 0 (1/2-tail-a-(1-ν.real Set.univ)) ≤ ν.real C := by
  rw [probReal_compl_eq_one_sub (μ := P) hc] at dom
  have k := measureReal_union_le (μ := ν) C Cᶜ
  rw [Set.union_compl_self] at k
  exact max_le measureReal_nonneg (by
    linarith [measureReal_mono (μ := P) h,measureReal_union_le (μ := P) C L])

/-- Lower bound for the weighted conditional interval probability. -/
theorem integrated_tail (μ : Measure Y) (w ψ bad : Y → ℝ) (m a u : ℝ)
    (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hw : ∀ y, w y ∈ Set.Icc (0:ℝ) a) (hb : ∀ y, bad y = 0 ∨ bad y = 1)
    (hg : ∀ y, bad y = 0 → m ≤ ψ y) (hp : ∀ y, 0 ≤ ψ y)
    (hi : Integrable w μ) (hj : Integrable bad μ) (hk : Integrable (fun y => w y*ψ y) μ)
    (hu : (∫ y, bad y ∂μ) ≤ u) :
    m * max 0 ((∫ y, w y ∂μ)-a*u) ≤ ∫ y, w y*ψ y ∂μ := by
  have pt : ∀ y, m*(w y-a*bad y) ≤ w y*ψ y := by
    intro y
    rcases hb y with h|h
    · rw [h,mul_zero,sub_zero,mul_comm]; exact mul_le_mul_of_nonneg_left (hg y h) (hw y).1
    · rw [h,mul_one]
      exact (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr (hw y).2)).trans
        (mul_nonneg (hw y).1 (hp y))
  have e := integral_mono ((hi.sub (hj.const_mul a)).const_mul m) hk pt
  rw [integral_const_mul, integral_sub' hi (hj.const_mul a),integral_const_mul] at e
  have g : 0 ≤ ∫ y, w y*ψ y ∂μ := integral_nonneg fun y => mul_nonneg (hw y).1 (hp y)
  exact overlap_tail _ _ _ _ _ _ hm g (mul_le_mul_of_nonneg_left hu ha) e

end BeyondFit
