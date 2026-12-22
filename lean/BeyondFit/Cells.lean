import BeyondFit.Plane
namespace BeyondFit
open MeasureTheory
variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

theorem shuffle (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × C × D => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have swap := ((measurePreserving_prodAssoc c b d).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id d)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc b c d))))
  exact (MeasurePreserving.symm _ (measurePreserving_prodAssoc a c (b.prod d))).comp
    (((MeasurePreserving.id a).prod swap).comp (measurePreserving_prodAssoc a b (c.prod d)))

abbrev Triple (X : Type) := X × X × X
noncomputable abbrev tripleLaw (a : Measure A) := a.prod (a.prod a)
noncomputable abbrev gauss₃ := tripleLaw std
noncomputable abbrev rawCells := tripleLaw gauss₃
noncomputable abbrev rt := Real.sqrt 2
noncomputable abbrev rt3 := Real.sqrt 3
noncomputable def project (p : Triple ℝ) :=
  (rt/2*(p.1-p.2.1),rt*rt3/6*(2*p.2.2-p.1-p.2.1))
theorem rt_sq : rt^2 = 2 := Real.sq_sqrt (by norm_num)
theorem rt3_sq : rt3^2 = 3 := Real.sq_sqrt (by norm_num)

theorem project_normal : MeasurePreserving project gauss₃ gauss₂ := by
  have h := turn_normal (rt/2) (rt/2) (by nlinarith [rt_sq])
    (by intro e;nlinarith [rt_sq])
  have k := turn_normal (-rt3/3) (-(rt*rt3)/3)
    (by linear_combination rt3^2/9*rt_sq + 1/3*rt3_sq)
    (by intro e;nlinarith [rt3_sq])
  have v := ((MeasurePreserving.id std).prod
    ((measurePreserving_fst (μ:=std) (ν:=std)).comp k)).comp
    ((measurePreserving_prodAssoc std std std).comp
    ((h.prod (MeasurePreserving.id std)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc std std std))))
  refine v.congr (by unfold project;fun_prop) (ae_of_all _ ?_)
  intro p
  change (rt/2*p.1-rt/2*p.2.1, -rt3/3*(rt/2*p.1+rt/2*p.2.1) -
    -(rt*rt3)/3*p.2.2) = _
  unfold project
  congr 1 <;> ring

noncomputable def cellMap (x : Triple (Triple ℝ)) : Triple ℝ × ℝ :=
  let a := project x.1
  let b := project x.2.1
  let c := project x.2.2
  let u := project (a.1,b.1,c.1)
  let v := project (a.2,b.2,c.2)
  ((u.1,u.2,v.1),v.2)

/-- Joint law of standardized D, X, Q and H. The nine raw cells are
independent, and no Gaussian-independence lemma is assumed. -/
theorem iid_cells : MeasurePreserving cellMap rawCells (gauss₃.prod std) := by
  have h := project_normal.prod (project_normal.prod project_normal)
  have g := ((shuffle std std gauss₂ gauss₂).comp
    ((MeasurePreserving.id gauss₂).prod (shuffle std std std std))).comp h
  have k := (project_normal.prod project_normal).comp g
  exact (((measurePreserving_prodAssoc std std std).prod (MeasurePreserving.id std)).comp
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc gauss₂ std std))).comp k

end BeyondFit
