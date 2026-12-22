import BeyondFit.Base

/-! A.1. All sums are finite. The weights here can depend on the very panel
being evaluated. The only restrictions on a signed contrast are its two sums. -/
namespace BeyondFit
open Matrix
variable {I T K : Type} [Fintype I] [Fintype T] [Fintype K]

def contrast (w : I → ℝ) (v : T → ℝ) (Y : I → T → ℝ) :=
  ∑ i, w i * ∑ j, v j * Y i j

theorem additive_zero (w : I → ℝ) (v : T → ℝ) (a : I → ℝ) (b : T → ℝ)
    (hw : ∑ i, w i = 0) (hv : ∑ j, v j = 0) :
    contrast w v (fun i j => a i + b j) = 0 := by
  simp only [contrast, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, hv,
    zero_mul, zero_add]

theorem exact_panel (w : I → ℝ) (v : T → ℝ) (a : I → ℝ) (b : T → ℝ)
    (A : I → K → ℝ) (F : T → K → ℝ) (noise treatment : I → T → ℝ)
    (hw : ∑ i, w i = 0) (hv : ∑ j, v j = 0) :
    contrast w v (fun i j => a i + b j + (∑ k, A i k * F j k) +
      noise i j + treatment i j) - contrast w v treatment =
      (∑ k, (∑ i, w i * A i k) * (∑ j, v j * F j k)) + contrast w v noise := by
  have h : contrast w v (fun i j => ∑ k, A i k * F j k) =
      ∑ k, (∑ i, w i * A i k) * (∑ j, v j * F j k) := by
    unfold contrast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have add := additive_zero w v a b hw hv
  simp only [contrast, mul_add, Finset.sum_add_distrib] at add h ⊢
  linarith

theorem center_blocks (h wq pv wMv uq pu uMv wMu uMu : ℝ) :
    (h-uq-pu+uMu) - (wq-wMu-uq+uMu) - (pv-uMv-pu+uMu) +
      (wMv-uMv-wMu+uMu) = h-wq-pv+wMv := by ring

theorem profile_intercept (p pv uM uMv wM wMv : ℝ) :
    (p-uM-(pv-uMv))-(wM-uM-wMv+uMv) = p-wM-(pv-wMv) := by ring

theorem estimates (y f₀ f₁ τ B₀ B₁ E₀ E₁ : ℝ)
    (h₀ : y-f₀ = τ+B₀+E₀) (h₁ : y-f₁ = τ+B₁+E₁) :
    (y-f₀)-(y-f₁) = f₁-f₀ ∧ f₁-f₀ = B₀-B₁+E₀-E₁ ∧
    y-f₁-B₁ = τ+E₁ := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem did_untreated (y11 y10 y01 y00 att : ℝ) :
    (y11+att-y10-y01+y00)-att = (y11-y10)-(y01-y00) := by ring

/-- A centered disturbance can be selected to be positive in both states. -/
theorem adaptive_example :
    ((1 : ℝ) + (-1))/2 = 0 ∧ ((-1 : ℝ)+1)/2 = 0 ∧
    (max (1 : ℝ) (-1) + max (-1 : ℝ) 1)/2 = 1 := by norm_num

theorem residual_additive (D P d p : ℝ) :
    D*P-(D-d)*(P-p) = (p*D-d*p) + d*P := by ring

theorem centered_sum (w D : I → ℝ) (d : ℝ) (hw : ∑ i, w i = 1)
    (hd : ∑ i, w i * D i = d) :
    ∑ i, w i * (D i - d) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, hd, one_mul, sub_self]

theorem bernoulli_second (w D : I → ℝ) (d : ℝ) (hw : ∑ i, w i = 1)
    (hd : ∑ i, w i * D i = d) (hb : ∀ i, D i = 0 ∨ D i = 1) :
    ∑ i, w i * (D i - d)^2 = d*(1-d) := by
  calc
    _ = ∑ i, (w i * D i * (1-2*d) + w i * d^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hb i with h | h <;> rw [h] <;> ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hd, hw]; ring

/-- Any fit satisfying the normal equation in the residual direction
has this unique slope. d,p need not be 1/2. -/
theorem partial_regression (y11 y10 y01 y00 d p slope : ℝ)
    (hd : 0 < d) (hd' : d < 1) (hp : 0 < p) (hp' : p < 1)
    (score : d*p*(1-d)*(1-p)*y11 - d*(1-p)*(1-d)*p*y10 -
      (1-d)*p*d*(1-p)*y01 + (1-d)*(1-p)*d*p*y00 =
      slope * (d*(1-d)) * (p*(1-p))) :
    slope = y11-y10-y01+y00 := by
  apply mul_left_cancel₀ (show d*(1-d)*(p*(1-p)) ≠ 0 from
    ne_of_gt (mul_pos (mul_pos hd (sub_pos.mpr hd')) (mul_pos hp (sub_pos.mpr hp'))))
  linear_combination -score

end BeyondFit
