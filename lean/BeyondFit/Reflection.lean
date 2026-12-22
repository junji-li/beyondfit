import BeyondFit.Design
namespace BeyondFit
noncomputable section

def flip8 (i : Row) : Row := (1-i.1,i.2.1,1-i.2.2)
theorem flip8_twice (i : Row) : flip8 (flip8 i) = i := by
  obtain ⟨a,b,c⟩ := i
  simp [flip8]

theorem flip8_weight (a b c : ℝ) (i : Row) :
    cubeWeights (-a) b (-c) i = cubeWeights a b c (flip8 i) := by
  have e : ∀ i : Fin 2, signBit (1-i) = -signBit i := by
    intro j;fin_cases j <;> norm_num [signBit]
  unfold cubeWeights sx sy sz flip8
  simp only [e]
  exact (reflected_cube _ _ _ _ _ _).1

set_option maxHeartbeats 1000000 in
theorem O2 :
    let v := 0.005*(oracle 0.003-oracle 1)/(0.15*oracle 0.03)
    let u := unitSol 0.03 0.003 0.1 v 0.1
    let w := unitSol 0.03 0.003 (-0.1) v (-0.1)
    let l := timeSol 0.03 0.003 0.05 0.15 (-0.05)
    let B := pairing8 0.03 0.003 (-0.1) v (-0.1) 0.05 0.15 (-0.05) w l
    PopBest 0.03 0.003 0.15 0.1 v 0.1 u ∧ PopBest 0.03 0.003 0.15 (-0.1) v (-0.1) w ∧
    PopBest 0.03 0.003 0 0.05 (0.15/√0.03) (-0.05/√0.003) l ∧
    (∀ i, 0 < u i ∧ 0 < w i ∧ 0 < l i ∧ w i = u (flip8 i)) ∧
    Set.range w = Set.range u ∧ (∑ i, w i^2) = ∑ i, u i^2 ∧
    unitFit 0.03 0.003 0.1 v 0.1 u = unitFit 0.03 0.003 (-0.1) v (-0.1) w ∧
    0.1*0.05+v*0.15+0.1*(-0.05) = (-0.1)*0.05+v*0.15+(-0.1)*(-0.05) ∧
    0.0108305 < 0.1^2+0.03*v^2+0.003*0.1^2 ∧ 0.1^2+0.03*v^2+0.003*0.1^2 < 0.0108315 ∧
    pairing8 0.03 0.003 0.1 v 0.1 0.05 0.15 (-0.05) u l = 0 ∧
    0.0073543935 < B ∧ B < 0.0073543945 := by
  intro v u w l B
  have e : ∀ g r x, moment g r (-x) = -moment g r x := by intros;unfold moment;ring
  have hg : (0:ℝ)<0.03 := by norm_num
  have hh : (0:ℝ)<0.003 := by norm_num
  have j := interior_best 0.03 0.003 0.15 0.1 v 0.1 hg hh (by norm_num) (by
    rw [show (0.15:ℝ)+0.1=0.25 by norm_num];exact O2_feasible.1)
  have k := interior_best 0.03 0.003 0.15 (-0.1) v (-0.1) hg hh (by norm_num) (by
    rw [show (0.15:ℝ)+0.1=0.25 by norm_num,e,e,abs_neg,abs_neg];exact O2_feasible.1)
  have t := interior_best 0.03 0.003 0 0.05 (0.15/√0.03) (-0.05/√0.003) hg hh (by norm_num)
    (by rw [zero_add,moment_div,moment_div];exact O2_feasible.2)
  have f : ∀ i, w i = u (flip8 i) := by
    intro i;unfold u w unitSol candidate
    rw [e,e,flip8_weight]
  refine ⟨j.1,k.1,t.1,fun i => ⟨j.2 i,k.2 i,t.2 i,f i⟩,?_,?_,?_,by ring,?_,?_,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨_,(f i).symm⟩
    · rintro ⟨i,rfl⟩;exact ⟨flip8 i,by rw [f,flip8_twice]⟩
  · unfold u w unitSol candidate;rw [e,e,(cube_moments _ _ _).2.2.2.2,
      (cube_moments _ _ _).2.2.2.2];ring
  · simp only [unitFit,u,w,unitSol,candidate,(cube_exp _ _ _).1,(cube_exp _ _ _).2.1,
      (cube_exp _ _ _).2.2,e];ring
  · norm_num [v,oracle]
  · norm_num [v,oracle]
  · unfold u l;rw [pair_interior _ _ _ _ _ _ _ _ hg hh];norm_num [v,oracle]
  · unfold B w l;rw [pair_interior _ _ _ _ _ _ _ _ hg hh];norm_num [v,oracle]
  · unfold B w l;rw [pair_interior _ _ _ _ _ _ _ _ hg hh];norm_num [v,oracle]

end
end BeyondFit
