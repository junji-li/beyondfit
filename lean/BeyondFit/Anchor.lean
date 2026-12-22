import BeyondFit.Design
namespace BeyondFit
noncomputable section
set_option maxHeartbeats 1000000

theorem O1 :
    let p : ℝ := (0.25-0.0001)/(1-0.0001)
    let x := 0.6*√p
    let z := 0.6*√(1-p)
    let u := unitSol 0.25 0.0001 0 0.6 0
    let v := cubeWeights 0 1 0
    let w := unitSol 0.25 0.0001 x 0 z
    let l := timeSol 0.25 0.0001 x 0 z
    let B := pairing8 0.25 0.0001 x 0 z x 0 z w l
    PopBest 0.25 0.0001 0.15 0 0.6 0 u ∧
    PopBest 0.25 0.0001 0 0 1.2 0 v ∧
    PopBest 0.25 0.0001 0.15 x 0 z w ∧ PopBest 0.25 0.0001 0 x (0/√0.25) (z/√0.0001) l ∧
    (∀ i, 0 < w i ∧ 0 < l i) ∧
    x^2+z^2=0.36 ∧ x^2+0.0001*z^2=0.25*0.6^2 ∧
    pairing8 0.25 0.0001 0 0.6 0 0 0.6 0 u v = 1/150 ∧
    0.26706 < B ∧ B < 0.267065 ∧
    timeFit8 0.25 0.0001 0 0.6 0 v = 0.1^2 ∧
    0.5155^2 < timeFit8 0.25 0.0001 x 0 z l ∧ timeFit8 0.25 0.0001 x 0 z l < 0.5165^2 := by
  intro p x z u v w l B
  have eg : (0:ℝ) < 0.25 := by norm_num
  have eh : (0:ℝ) < 0.0001 := by norm_num
  have e : √(0.0001:ℝ) = 0.01 := by
    rw [Real.sqrt_eq_iff_eq_sq eh.le (by norm_num)];norm_num
  have a : x^2 = 0.36*p := by
    unfold x;rw [mul_pow,Real.sq_sqrt (by unfold p;norm_num)];ring
  have b : z^2 = 0.36*(1-p) := by
    unfold z;rw [mul_pow,Real.sq_sqrt (by unfold p;norm_num)];ring
  have j := interior_best 0.25 0.0001 0.15 x 0 z eg eh (by norm_num) (by
    rw [show (0.15:ℝ)+0.1=0.25 by norm_num,show moment 0.25 0.25 0=0 by norm_num [moment],
      abs_zero,add_zero];exact O1_feasible.1)
  have k := interior_best 0.25 0.0001 0 x (0/√0.25) (z/√0.0001) eg eh (by norm_num) (by
    rw [zero_add,zero_div,e,show moment 0.25 0.1 0=0 by norm_num [moment],abs_zero,add_zero]
    exact O1_feasible.2)
  have m : B = 0.36*p*oracle 1 + 0.36*(1-p)*oracle 0.0001 := by
    unfold B w l;rw [pair_interior _ _ _ _ _ _ _ _ eg eh,← sq,← sq z,a,b];ring
  have t := time_mse 0.25 0.0001 x 0 z eg eh
  rw [a,b] at t
  refine ⟨(interior_best _ _ _ _ _ _ eg eh (by norm_num) (by norm_num [moment])).1,
    ?_,j.1,k.1,fun i => ⟨j.2 i,k.2 i⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply pop_best _ _ _ _ _ _ eg.le eh.le _ (cube_moments 0 1 0).1
      (cube_nonnegative _ _ _ (by norm_num))
    rw [zero_add];exact face_solution
  · rw [a,b];ring
  · rw [a,b];unfold p;norm_num
  · simp only [pairing8,u,v,unitSol,candidate,(cube_exp _ _ _).1,
      (cube_exp _ _ _).2.1,(cube_exp _ _ _).2.2]
    rw [show √(0.25:ℝ)=0.5 by rw [Real.sqrt_eq_iff_eq_sq eg.le (by norm_num)];norm_num];norm_num [moment]
  · rw [m];norm_num [p,oracle]
  · rw [m];norm_num [p,oracle]
  · simp only [timeFit8,v,(cube_exp _ _ _).1,(cube_exp _ _ _).2.1,(cube_exp _ _ _).2.2]
    rw [show √(0.25:ℝ)=0.5 by rw [Real.sqrt_eq_iff_eq_sq eg.le (by norm_num)];norm_num];norm_num [moment]
  · unfold l;rw [t];norm_num [p,moment]
  · unfold l;rw [t];norm_num [p,moment]

end
end BeyondFit
