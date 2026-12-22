import BeyondFit.Oracle
namespace BeyondFit

noncomputable def exposure (w : Row → ℝ) (s : Row → ℝ) := ∑ i, w i*s i

/-- Both sides use the same quadratic in normalized cube moments. For
time weights the targets are c_j / sqrt(g_j), for units they are d_j. -/
noncomputable def oracleLoss (g h r x y z : ℝ) (w : Row → ℝ) :=
  (x-exposure w sx)^2 + g*(y-exposure w sy)^2 + h*(z-exposure w sz)^2 +
  r * (∑ i, w i^2)

theorem oracle_optimal (g h r x y z : ℝ) (hg : 0 < g) (hh : 0 < h) (hr : 0 < r)
    (w : Row → ℝ) (hw : ∑ i, w i = 1) :
    let a := moment 1 r x
    let b := moment g r y
    let c := moment h r z
    oracleLoss g h r x y z (cubeWeights a b c) ≤ oracleLoss g h r x y z w := by
  intro a b c
  obtain ⟨_,u,v,t,k⟩ := cube_moments a b c
  unfold oracleLoss exposure
  rw [u,v,t,k,cube_projection w hw]
  have s : ∀ (G X W : ℝ), 0 < G →
      G*(X-moment G r X)^2 + r*(moment G r X)^2/8 ≤ G*(X-W)^2+r*W^2/8 := by
    intro G X W e
    apply sub_nonneg.mp
    rw [moment_minimum _ _ _ _ e hr]
    positivity
  let A := ∑ i, w i*sx i
  let B := ∑ i, w i*sy i
  let C := ∑ i, w i*sz i
  have e : 0 ≤ r * ∑ i, (w i-cubeWeights A B C i)^2 :=
    mul_nonneg hr.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold a b c
  linarith only [e,s 1 x A one_pos,s g y B hg,s h z C hh]

theorem face_solution (w : Row → ℝ) (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) :
    oracleLoss 0.25 0.0001 0.1 0 1.2 0 (cubeWeights 0 1 0) ≤
      oracleLoss 0.25 0.0001 0.1 0 1.2 0 w := by
  obtain ⟨_,u,v,t,k⟩ := cube_moments 0 1 0
  unfold oracleLoss exposure
  rw [u,v,t,k,cube_projection w hw]
  let A := ∑ i, w i*sx i
  let B := ∑ i, w i*sy i
  let C := ∑ i, w i*sz i
  have e : 0 ≤ ∑ i, (w i-cubeWeights A B C i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b : 0.5*B ≤ 0.5 := by
    unfold B;rw [Finset.mul_sum]
    simpa only [mul_left_comm (0.5:ℝ)] using face_bound w hw hn
  linarith only [e,boundary_optimal _ b,sq_nonneg A,sq_nonneg C]

theorem O1_feasible :
    let p : ℝ := (0.25-0.0001)/(1-0.0001)
    let x := 0.6*Real.sqrt p
    let z := 0.6*Real.sqrt (1-p)
    |moment 1 0.25 x| + |moment 0.0001 0.25 z| < 1 ∧
    |moment 1 0.1 x| + |moment 0.0001 0.1 (z/0.01)| < 1 := by
  intro p x z
  have hp : 0 ≤ p := by unfold p;norm_num
  have l : 0 ≤ 1-p := by unfold p;norm_num
  have e : Real.sqrt p ≤ 0.5 := by
    have k : p ≤ 0.5^2 := by unfold p;norm_num
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,k⟩
  have j : Real.sqrt (1-p) ≤ 1 := by nlinarith [Real.sq_sqrt l]
  unfold x z moment
  repeat' rw [abs_of_nonneg (by positivity)]
  generalize Real.sqrt p = A at e ⊢
  generalize Real.sqrt (1-p) = B at j ⊢
  norm_num at e j ⊢
  constructor <;> linarith

theorem O2_feasible :
    let v := 0.005*(oracle 0.003-oracle 1)/(0.15*oracle 0.03)
    |moment 1 0.25 0.1|+|moment 0.03 0.25 v|+|moment 0.003 0.25 0.1| < 1 ∧
    |moment 1 0.1 0.05| + |moment 0.03 0.1 0.15 / Real.sqrt 0.03| +
      |moment 0.003 0.1 (-0.05) / Real.sqrt 0.003| < 1 := by
  have e : 0.17 < Real.sqrt 0.03 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.03),Real.sqrt_nonneg 0.03]
  have f : 0.05 < Real.sqrt 0.003 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.003),Real.sqrt_nonneg 0.003]
  have a : |moment 0.03 0.1 0.15 / Real.sqrt 0.03| < 0.64 := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_lt_iff₀ (by positivity)]
    generalize Real.sqrt 0.03 = A at e ⊢
    norm_num [moment];linarith
  have b : |moment 0.003 0.1 (-0.05) / Real.sqrt 0.003| < 0.2 := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_lt_iff₀ (by positivity)]
    generalize Real.sqrt 0.003 = A at f ⊢
    norm_num [moment];linarith
  constructor
  · norm_num [moment,oracle]
  · have t : |moment 1 0.1 0.05| < 0.05 := by norm_num [moment]
    linarith

end BeyondFit
