import BeyondFit.Attain
/-! B.1. Three-axis expected-loss coordinates under the population
intercept. The expressions below are independent of the simulation files. -/
namespace BeyondFit
noncomputable def moment (g r x : ℝ) := 8*g*x/(8*g+r)

theorem moment_minimum (g r x z : ℝ) (hg : 0 < g) (hr : 0 < r) :
    let y := moment g r x
    g*(x-z)^2+r*z^2/8 - (g*(x-y)^2+r*y^2/8) = (g+r/8)*(z-y)^2 := by
  have hd : 8*g+r ≠ 0 := by positivity
  dsimp only [moment]; field_simp; ring

theorem boundary_optimal (z : ℝ) (hz : z ≤ 0.5) :
    (0.6-0.5)^2+0.1*0.5^2/(8*0.25) ≤ (0.6-z)^2+0.1*z^2/(8*0.25) := by
  nlinarith [sq_nonneg (z-0.5)]

theorem O1_scales :
    let p : ℝ := (0.25-0.0001)/(1-0.0001)
    let eu := 0.36*(p*(1-moment 1 0.25 1)^2+
      0.0001*(1-p)*(1-moment 0.0001 0.25 1)^2)
    let et := 0.36*(p*(1-moment 1 0.10 1)^2+
      (1-p)*(1-moment 0.0001 0.10 1)^2)
    p+0.0001*(1-p)=0.25 ∧ eu < 0.25*(0.6-moment 0.25 0.25 0.6)^2 ∧
    0.5155^2 < et ∧ et < 0.5165^2 := by
  norm_num [moment]

noncomputable def cube (a b c i j k : ℝ) := (1+a*i+b*j+c*k)/8

theorem reflected_cube (a b c i j k : ℝ) :
    cube (-a) b (-c) i j k = cube a b c (-i) j (-k) ∧
    (-a)^2+b^2+(-c)^2 = a^2+b^2+c^2 := by
  unfold cube; constructor <;> ring

theorem cube_extrema (a b c : ℝ) (i j k : ℝ) (hi : |i|=1) (hj : |j|=1) (hk : |k|=1) :
    cube a b c i j k ∈ Set.Icc ((1-|a|-|b|-|c|)/8) ((1+|a|+|b|+|c|)/8) := by
  have aux : ∀ x y : ℝ, |y|=1 → -|x| ≤ x*y ∧ x*y ≤ |x| := by
    intro x y hy; rw [← abs_le,abs_mul,hy,mul_one]
  unfold cube
  constructor <;> linarith [aux a i hi,aux b j hj,aux c k hk]

set_option maxHeartbeats 800000 in
theorem O2_diagnostics :
    let v := 0.005*(oracle 0.003-oracle 1)/(0.15*oracle 0.03)
    let a := moment 1 0.25 0.1
    let b := moment 0.03 0.25 v
    let c := moment 0.003 0.25 0.1
    let i := moment 1 0.1 0.05
    let j := moment 0.03 0.1 0.15
    let k := moment 0.003 0.1 (-0.05)
    let fitU := (0.1-a)^2+0.03*(v-b)^2+0.003*(0.1-c)^2
    let fitT := (0.05-i)^2+(0.15-j)^2+(-0.05-k)^2
    let essU := 8/(1+a^2+b^2+c^2)
    let essT := 8/(1+i^2+j^2/0.03+k^2/0.003)
    let maxU := (1+a+b+c)/8
    0.015565^2 < fitU ∧ fitU < 0.015575^2 ∧
    0.059765^2 < fitT ∧ fitT < 0.059775^2 ∧
    7.8745 < essU ∧ essU < 7.8755 ∧ 5.6835 < essT ∧ essT < 5.6845 ∧
    0.148215 < maxU ∧ maxU < 0.148225 ∧
    |a|+|b|+|c| < 1 ∧ |i| + |j|/0.1732 + |k|/0.05477 < 1 := by
  norm_num [oracle,moment]

theorem O2_time_max :
    let i := moment 1 0.1 0.05
    let j := moment 0.03 0.1 0.15
    let k := moment 0.003 0.1 (-0.05)
    let m := (1+i+j/√0.03-k/√0.003)/8
    0.229665 < m ∧ m < 0.229675 := by
  have a : 0.173205 ≤ √(0.03:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.03),Real.sqrt_nonneg (0.03:ℝ)]
  have b : √(0.03:ℝ) ≤ 0.173206 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.03)]
  have c : 0.054772 ≤ √(0.003:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.003),Real.sqrt_nonneg (0.003:ℝ)]
  have d : √(0.003:ℝ) ≤ 0.054773 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.003)]
  have e := div_le_div₀ (show 0 ≤ moment 0.03 0.1 0.15 by norm_num [moment]) le_rfl (by norm_num) a
  have f := div_le_div₀ (show 0 ≤ moment 0.03 0.1 0.15 by norm_num [moment]) le_rfl (by linarith) b
  have g := div_le_div₀ (show 0 ≤ -moment 0.003 0.1 (-0.05) by norm_num [moment]) le_rfl (by norm_num) c
  have h := div_le_div₀ (show 0 ≤ -moment 0.003 0.1 (-0.05) by norm_num [moment]) le_rfl (by linarith) d
  dsimp only
  rw [sub_eq_add_neg,← neg_div]
  unfold moment at *
  constructor <;> linarith only [e,f,g,h]

end BeyondFit
