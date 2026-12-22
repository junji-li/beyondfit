import BeyondFit.Twins
import BeyondFit.Slices
namespace BeyondFit
open MeasureTheory
abbrev Row := Fin 2 × Fin 2 × Fin 2
def signBit (i : Fin 2) : ℝ := if i = 0 then 1 else -1
def sx (p : Row) := signBit p.1
def sy (p : Row) := signBit p.2.1
def sz (p : Row) := signBit p.2.2

noncomputable def cubeWeights (a b c : ℝ) (p : Row) := cube a b c (sx p) (sy p) (sz p)

theorem cube_moments (a b c : ℝ) :
    let w := cubeWeights a b c
    (∑ i, w i) = 1 ∧ (∑ i, w i*sx i) = a ∧ (∑ i, w i*sy i) = b ∧
    (∑ i, w i*sz i) = c ∧ (∑ i, (w i)^2) = (1+a^2+b^2+c^2)/8 := by
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,cubeWeights,cube,sx,sy,sz,signBit]
  all_goals repeat' first | constructor | ring1

theorem cube_projection (w : Row → ℝ) (hw : ∑ i, w i = 1) :
    let a := ∑ i, w i*sx i
    let b := ∑ i, w i*sy i
    let c := ∑ i, w i*sz i
    (∑ i, w i^2) = (1+a^2+b^2+c^2)/8 + ∑ i, (w i-cubeWeights a b c i)^2 := by
  intro a b c
  have g : (∑ i, w i*cubeWeights a b c i) = (1+a^2+b^2+c^2)/8 := by
    calc
      _ = ∑ i, (w i+(w i*sx i)*a+(w i*sy i)*b+(w i*sz i)*c)/8 := by
        apply Finset.sum_congr rfl
        intros;unfold cubeWeights cube;ring
      _ = _ := by
        rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
          ← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,hw]
        unfold a b c;ring
  have e := (cube_moments a b c).2.2.2.2
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] 
  linarith

theorem face_bound (w : Row → ℝ) (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) :
    (∑ i, w i*(0.5*sy i)) ≤ 0.5 := by
  calc
    _ ≤ ∑ i, w i*0.5 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hn i)
      unfold sy signBit;split <;> norm_num
    _ = _ := by rw [← Finset.sum_mul,hw,one_mul]

theorem cube_nonnegative (a b c : ℝ) (h : |a|+|b|+|c| ≤ 1) :
    ∀ p, 0 ≤ cubeWeights a b c p := by
  have v : ∀ i, |signBit i|=1 := by intro i;unfold signBit;split <;> norm_num
  intro p
  exact (show 0 ≤ (1-|a|-|b|-|c|)/8 by linarith).trans
    (cube_extrema a b c _ _ _ (v p.1) (v p.2.1) (v p.2.2)).1

theorem noise_penalty {Y I : Type} [MeasurableSpace Y] [Fintype I] [DecidableEq I]
    (μ : Measure Y) (ε : I → Y → ℝ) (w : I → ℝ) (σ : ℝ)
    (hi : ∀ i j, Integrable (fun y => ε i y * ε j y) μ)
    (cov : ∀ i j, (∫ y, ε i y * ε j y ∂μ) = if i=j then σ else 0) :
    (∫ y, (∑ i, w i * ε i y)^2 ∂μ) = σ * (∑ i, w i^2) := by
  have h : ∀ i j, Integrable (fun y => w i*ε i y*(w j*ε j y)) μ := by
    intro i j
    simpa only [mul_mul_mul_comm (w i) (w j)] using (hi i j).const_mul (w i*w j)
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h j i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h j i)]
  simp_rw [mul_mul_mul_comm (w _) (ε _ _),integral_const_mul,cov]
  simp [mul_comm]

end BeyondFit
