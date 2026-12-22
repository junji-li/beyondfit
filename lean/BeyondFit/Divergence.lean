import BeyondFit.Slab
namespace BeyondFit
open MeasureTheory Set

theorem D2_proxy (d x q u v w m P Q γ δ Δ : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let D := fun y : Triple ℝ => u*y.1
    let X := fun y : Triple ℝ => v*y.2.1
    let Z := fun y : Triple ℝ => w*y.2.2
    let a := fun y => fit (D y) (X y) γ
    let l := fun y => fit (D y) (Z y) δ
    let g := fun y => forecast (D y) (X y) (Z y) (a y) (l y)
    let b := fun y => visible m P Q (a y) (l y) + Δ
    ¬ Integrable (fun y => |X y*Z y/D y - (g y+b y)|)
      ((normal d).prod ((normal x).prod (normal q))) := by
  intro D X Z a l g b
  let M := (|P|+|m|)*(|Q|+|m|)/|m|
  apply independent_pole d x q u v w (2*w+2*v+u+(M+|Δ|)) hu hv hw
    (by unfold M;positivity) (fun y => g y + b y)
  intro y c h k
  have A : |a y| ≤ 1 := abs_le.mpr (clip_bound _)
  have L : |l y| ≤ 1 := abs_le.mpr (clip_bound _)
  have dx : |D y| ≤ u := by
    unfold D;rw [abs_mul,abs_of_pos hu,abs_of_pos c.1]
    exact mul_le_of_le_one_right hu.le c.2
  have xx : |X y| ≤ 2*v := by
    have z : 0 < y.2.1 := lt_trans zero_lt_one h.1
    unfold X;rw [abs_mul,abs_of_pos hv,abs_of_pos z,mul_comm]
    exact mul_le_mul_of_nonneg_right h.2 hv.le
  have zz : |Z y| ≤ 2*w := by
    have z : 0 < y.2.2 := lt_trans zero_lt_one k.1
    unfold Z;rw [abs_mul,abs_of_pos hw,abs_of_pos z,mul_comm]
    exact mul_le_mul_of_nonneg_right k.2 hw.le
  apply (abs_add_le _ _).trans
  apply add_le_add
  · unfold g forecast
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    apply add_le_add
    · apply (abs_add_le _ _).trans
      rw [abs_mul (a y) (Z y),abs_mul (l y) (X y)]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) A).trans zz)
        ((mul_le_of_le_one_left (abs_nonneg _) L).trans xx)
    · exact (mul_le_of_le_one_right (by positivity) L).trans
        ((mul_le_of_le_one_right (abs_nonneg _) A).trans dx)
  · unfold b
    apply (abs_add_le _ _).trans
    apply add_le_add_left
    unfold visible M
    rw [abs_div,abs_mul]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · exact (abs_sub _ _).trans (by rw [abs_mul];gcongr;exact mul_le_of_le_one_right (abs_nonneg _) A)
    · exact (abs_sub _ _).trans (by rw [abs_mul];gcongr;exact mul_le_of_le_one_right (abs_nonneg _) L)

end BeyondFit
