import BeyondFit.Unimodal
import BeyondFit.Overlap
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y I : Type} [MeasurableSpace Y] [Fintype I]

theorem normal_tail (r : ℝ) : (normal 0).real {z | r < |z|} ≤ 2*Phi (-r) := by
  have e := measureReal_union_le (μ:=normal 0) (Iic (-r)) (Ici r)
  rw [lower_mass,upper_mass,sub_zero,zero_sub,← two_mul] at e
  apply le_trans _ e
  refine measureReal_mono ?_
  intro z hz
  change r < |z| at hz
  rcases lt_abs.mp hz with g|g
  · exact Or.inr g.le
  · exact Or.inl (by change z ≤ -r;linarith)

theorem residual_tail (μ : Measure Y) [IsProbabilityMeasure μ]
    (V w : Y → I → ℝ) (r v : ℝ) (hv : 0 < v)
    (hw : ∀ y i, 0 ≤ w y i) (hs : ∀ y, ∑ i, w y i = 1)
    (law : ∀ i, MeasurePreserving (fun y => V y i/v) μ (normal 0)) :
    μ.real {y | r < |∑ i, w y i*V y i|} ≤ 2*Fintype.card I*Phi (-r/v) := by
  let B := {z : ℝ | r/v < |z|}
  have b : MeasurableSet B := measurableSet_lt measurable_const continuous_abs.measurable
  let A := fun i => (fun y => V y i/v) ⁻¹' B
  have h : {y | r < |∑ i, w y i*V y i|} ⊆ ⋃ i, A i := by
    intro y hy
    by_contra hh
    apply not_lt.mpr (simplex_absolute (w y) (V y) r (hw y) (hs y) ?_) hy
    intro i
    by_contra! h
    apply hh
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change r/v < |V y i/v|
    rw [abs_div,abs_of_pos hv];gcongr
  refine (measureReal_mono h).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  have a : ∀ i, μ.real (A i) ≤ 2*Phi (-(r/v)) := fun i =>
    ((law i).measureReal_preimage b.nullMeasurableSet).trans_le (normal_tail _)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,neg_div];exact le_of_eq (by ring)

theorem bounded_weight (κ z : ℝ) (hk : 0 ≤ κ) :
    weight κ z ∈ Icc (0:ℝ) (Real.exp (-(κ^2)/8)) ∧ Real.exp (-(κ^2)/8) ≤ 1 := by
  have e := Real.exp_le_one_iff.mpr (show -κ*|z|/2 ≤ 0 by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (abs_nonneg _)) (by norm_num))
  exact ⟨⟨by unfold weight;positivity,mul_le_of_le_one_right (Real.exp_pos _).le e⟩,
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg κ])⟩

theorem T3_tail (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ s d τ r v : ℝ) (hk : 0 ≤ κ) (hs : 0 < s) (hd : 0 ≤ d) (hv : 0 < v)
    {b c : Y × ℝ → ℝ} (hb : Measurable b) (hc : Measurable c) (gap : ∀ y, d ≤ c y-b y)
    (V w : Y × ℝ → I → ℝ) (hw : ∀ y i, 0 ≤ w y i) (hw' : ∀ y, ∑ i, w y i = 1)
    (law : ∀ i, MeasurePreserving (fun y => V y i/v) (μ.prod (normal 0)) (normal 0))
    (hm : Measurable (fun y => ∑ i, w y i*V y i)) :
    let u := fun y => τ + ∑ i, w y i*V y i
    psi s (d/2) (|τ|+r) * max 0 (2*Phi (-κ/2) -
      Real.exp (-(κ^2)/8)*(2*Fintype.card I*Phi (-r/v))) ≤
      (world μ (-(κ/2)) ⊓ world μ (κ/2)).real (disagree s b c u) := by
  classical
  intro u
  let P := μ.prod (normal 0)
  let R := fun y => ∑ i, w y i*V y i
  let A := {y | r < |R y|}
  let G := A.indicator (fun _ => (1:ℝ))
  let W := fun y : Y × ℝ => weight κ y.2
  let F := fun y => psi s ((c y-b y)/2) (u y)
  have ma : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  have mw : Measurable W := by unfold W weight;fun_prop
  have hu : Measurable u := measurable_const.add hm
  have mf : Measurable F := by
    have := Phi_continuous.measurable;unfold F psi;fun_prop
  have wg : ∀ y, W y ∈ Icc (0:ℝ) 1 := fun y =>
    ⟨(bounded_weight κ y.2 hk).1.1,(bounded_weight κ y.2 hk).1.2.trans (bounded_weight κ y.2 hk).2⟩
  have fg : ∀ y, F y ∈ Icc (0:ℝ) 1 := fun y =>
    psi_range _ _ _ hs (by linarith [gap y])
  have gg : ∀ y, G y = 0 ∨ G y = 1 := by intro y;by_cases h : y ∈ A <;> simp [G,h]
  have mg : Measurable G := measurable_const.indicator ma
  have gi := unit_integrable P mg (by intro y;rcases gg y with h|h <;> simp [h])
  have k : (∫ y, G y ∂P) = P.real A := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P
      (by intro y;rcases gg y with h|h <;> simp [h])) mg.aestronglyMeasurable]
    have e : (fun y => ENNReal.ofReal (G y)) = A.indicator (fun _ => (1:ENNReal)) := by
      ext y;by_cases h : y ∈ A <;> simp [G,h]
    rw [e,lintegral_indicator_const ma,one_mul];rfl
  rw [midpoint_measure _ _ hk,world,weight_slice _ _ mw (fun y => (wg y).1)
    (disagree_ms s hb hc hu),← tilt_mean μ κ hk]
  have bc : ∀ y, b y ≤ c y := by intro y;linarith [gap y]
  simp_rw [post_window s hs b c u _ (bc _)]
  apply integrated_tail P W F G _ _ _ (psi_range _ _ _ hs (by positivity)).1
    (Real.exp_pos _).le (fun y => (bounded_weight κ y.2 hk).1) gg _ (fun y => (fg y).1)
    (unit_integrable P mw wg) gi (unit_integrable P (mw.mul mf) _) (k.trans_le
      (residual_tail P V w r v hv hw hw' law))
  · intro y hy
    have e : |R y| ≤ r := le_of_not_gt (by intro z;simp [G,show y ∈ A from z] at hy)
    exact psi_lower _ _ _ _ _ hs (by positivity) (by linarith [gap y])
      ((abs_add_le τ (R y)).trans (by gcongr))
  · intro y
    exact ⟨mul_nonneg (wg y).1 (fg y).1,
      (mul_le_of_le_one_right (wg y).1 (fg y).2).trans (wg y).2⟩

end BeyondFit
