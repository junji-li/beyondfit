import BeyondFit.Population
namespace BeyondFit
noncomputable section

def candidate (g h r x y z : ℝ) :=
  cubeWeights (moment 1 (r+0.1) x) (moment g (r+0.1) y) (moment h (r+0.1) z)

theorem interior_best (g h r x y z : ℝ) (hg : 0 < g) (hh : 0 < h) (hr : 0 < r+0.1)
    (e : |moment 1 (r+0.1) x| + |moment g (r+0.1) y| + |moment h (r+0.1) z| < 1) :
    let u := candidate g h r x y z
    PopBest g h r x y z u ∧ ∀ i, 0 < u i := by
  intro u
  obtain ⟨a,b,c⟩ := cube_simplex_solution g h (r+0.1) x y z hg hh hr e.le
  refine ⟨pop_best g h r x y z hg.le hh.le u a b (fun w hw _ => c w hw),?_⟩
  have v : ∀ i, |signBit i|=1 := by intro i;unfold signBit;split <;> norm_num
  intro i
  exact lt_of_lt_of_le (by linarith only [e])
    (cube_extrema (moment 1 (r+0.1) x) (moment g (r+0.1) y)
      (moment h (r+0.1) z) _ _ _ (v i.1) (v i.2.1) (v i.2.2)).1

def unitSol (g h x y z : ℝ) := candidate g h 0.15 x y z
def timeSol (g h a b c : ℝ) := candidate g h 0 a (b/√g) (c/√h)
def pairing8 (g h x y z a b c : ℝ) (u v : Row → ℝ) :=
  (x-exposure u sx)*(a-exposure v sx) +
  (y-exposure u sy)*(b-√g*exposure v sy) +
  (z-exposure u sz)*(c-√h*exposure v sz)
def unitFit (g h x y z : ℝ) (u : Row → ℝ) :=
  (x-exposure u sx)^2 + g*(y-exposure u sy)^2 + h*(z-exposure u sz)^2
def timeFit8 (g h a b c : ℝ) (v : Row → ℝ) :=
  (a-exposure v sx)^2 + (b-√g*exposure v sy)^2 + (c-√h*exposure v sz)^2

theorem cube_exp (a b c : ℝ) : exposure (cubeWeights a b c) sx = a ∧
    exposure (cubeWeights a b c) sy = b ∧ exposure (cubeWeights a b c) sz = c := by
  obtain ⟨_,p,q,r,_⟩ := cube_moments a b c
  exact ⟨p,q,r⟩

theorem pair_interior (g h x y z a b c : ℝ) (hg : 0 < g) (hh : 0 < h) :
    pairing8 g h x y z a b c (unitSol g h x y z) (timeSol g h a b c) =
      x*a*oracle 1 + y*b*oracle g + z*c*oracle h := by
  have e := oracle_coordinate 1 x a one_pos
  rw [Real.sqrt_one,div_one,one_mul] at e
  simp only [pairing8,unitSol,timeSol,candidate,show (0.15:ℝ)+0.1=0.25 by norm_num,
    zero_add,(cube_exp _ _ _).1,(cube_exp _ _ _).2.1,(cube_exp _ _ _).2.2,
    e,oracle_coordinate _ _ _ hg,oracle_coordinate _ _ _ hh]

theorem moment_div (g r a b : ℝ) : moment g r (a/b) = moment g r a / b := by
  unfold moment;ring

theorem time_square (g b : ℝ) (hg : 0 < g) :
    (b-√g*moment g 0.1 (b/√g))^2 = b^2*(1-moment g 0.1 1)^2 := by
  rw [moment_div,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hg).ne']
  unfold moment;ring

theorem time_mse (g h a b c : ℝ) (hg : 0 < g) (hh : 0 < h) :
    timeFit8 g h a b c (timeSol g h a b c) =
    a^2*(1-moment 1 0.1 1)^2 + b^2*(1-moment g 0.1 1)^2 + c^2*(1-moment h 0.1 1)^2 := by
  simp only [timeFit8,timeSol,candidate,zero_add,(cube_exp _ _ _).1,(cube_exp _ _ _).2.1,
    (cube_exp _ _ _).2.2,time_square _ _ hg,time_square _ _ hh]
  unfold moment;ring

/-- Each centered axis has squared length eight. The corresponding
eight-by-eight signal is U diag(8,8√g,8√h) Uᵀ. -/
def frame8 (i : Row) (j : Fin 3) : ℝ := ![sx i,sy i,sz i] j / √8

theorem cube_spectrum (g h : ℝ) :
    (∀ k, ∑ i, frame8 i k = 0) ∧
    (∀ j k, ∑ i, frame8 i j * frame8 i k = if j=k then 1 else 0) ∧
    ∀ i j, sx i*sx j + √g*sy i*sy j + √h*sz i*sz j =
      ∑ k, frame8 i k * (![8,8*√g,8*√h] k * frame8 j k) := by
  have e : √(8:ℝ) * √8 = 8 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_,?_,?_⟩
  · intro k
    fin_cases k <;> norm_num [frame8,Fintype.sum_prod_type,Fin.sum_univ_two,sx,sy,sz,signBit]
      <;> ring
  · intro j k
    simp only [frame8,div_mul_div_comm,e,← Finset.sum_div]
    fin_cases j <;> fin_cases k <;>
      norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,sx,sy,sz,signBit]
  · intro i j
    have t : ∀ x y z : ℝ, x/√8*(y*(z/√8)) = x*(y*z)/8 := by
      intros;rw [← mul_div_assoc,div_mul_div_comm,e]
    simp only [frame8,t,Fin.sum_univ_succ]
    simp;ring

end
end BeyondFit
