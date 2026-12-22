import BeyondFit.Shifted
namespace BeyondFit
open MeasureTheory Set Filter Topology
noncomputable section
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

def ShiftGuarantee (r s b m n : ℝ) (f v d : ℕ → Y → ℝ) : Prop :=
  let C := (minNormal m n).real (Ioc (-r/s) ((b-r)/s))
  let O := fun i => ∫ y, shiftedFloor r s b m n (f i y) (d i y) ∂μ
  let S := fun i => max
    (chance μ (fun y => m-d i y) (mistake r s (f i) (callAbove r s (v i))))
    (chance μ (fun y => n+d i y) (mistake r s (-f i) (callAbove r s (-v i))))
  0 < C ∧ Tendsto O atTop (𝓝 C) ∧ Tendsto S atTop (𝓝 0) ∧
  ∀ A : ℕ → Set (Y × ℝ), (∀ i, MeasurableSet (A i)) →
    let R := fun i => max
      (chance μ (fun y => m-d i y) (mistake r s (f i) (A i)))
      (chance μ (fun y => n+d i y) (mistake r s (-f i) (A i)))
    (∀ i, O i / 2 ≤ R i) ∧ ∀ᶠ i in atTop, S i < R i

theorem robust_limit (r s b m n : ℝ) (hs : 0 < s) (hb : 0 < b) (f v d : ℕ → Y → ℝ)
    (hf : ∀ i, Measurable (f i)) (hv : ∀ i, Measurable (v i)) (hd : ∀ i, Measurable (d i))
    (t : ∀ y, Tendsto (fun i => f i y) atTop (𝓝 b) ∧ Tendsto (fun i => v i y) atTop (𝓝 b) ∧
      Tendsto (fun i => d i y) atTop (𝓝 0)) :
    ShiftGuarantee μ r s b m n f v d := by
  let C := (minNormal m n).real (Ioc (-r/s) ((b-r)/s))
  let F := fun i y => shiftedFloor r s b m n (f i y) (d i y)
  have p : 0 < C := minNormal_positive m n _ _ (by gcongr;linarith)
  have q : C ≤ 1 := (ENNReal.toReal_mono (measure_ne_top _ _)
    (minNormal_le m n (Ioc (-r/s) ((b-r)/s))).1).trans measureReal_le_one
  have mf : ∀ i, Measurable (F i) := by
    intro i;unfold F shiftedFloor;fun_prop
  have k : ∀ i y, F i y ∈ Icc (0:ℝ) 1 := by
    intro i y
    exact ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ (by positivity)).trans q)⟩
  have ht : ∀ y, Tendsto (fun i => F i y) atTop (𝓝 C) := by
    intro y
    have j : Continuous (fun x : ℝ × ℝ => shiftedFloor r s b m n x.1 x.2) := by
      unfold shiftedFloor;fun_prop
    have a := (j.tendsto (b,0)).comp ((t y).1.prodMk_nhds (t y).2.2)
    unfold C at p ⊢
    simpa only [Function.comp_def,F,shiftedFloor,sub_self,abs_zero,mul_zero,add_zero,
      sub_zero,max_eq_right p.le] using a
  have o := bounded_mean μ F (fun _ => C) mf k measurable_const (fun _ => ⟨p.le,q⟩) (ae_of_all μ ht)
  rw [integral_const,probReal_univ,one_smul] at o
  have i₁ : ∀ i, Measurable (fun y => m-d i y) := fun i => measurable_const.sub (hd i)
  have i₂ : ∀ i, Measurable (fun y => n+d i y) := fun i => measurable_const.add (hd i)
  have e := (signed_vanish μ r (fun _ => s) (fun _ => hs) f v (fun i y => m-d i y)
    hf hv i₁ (by
      intro y
      obtain ⟨a,b',c⟩ := t y
      exact ⟨_,(Phi_continuous.tendsto _).comp (((a.sub_const r).div_const s).sub (c.const_sub m)),
        (Phi_continuous.tendsto _).comp (((b'.sub_const r).div_const s).sub (c.const_sub m))⟩)).max
    (signed_vanish μ r (fun _ => s) (fun _ => hs) (-f) (-v) (fun i y => n+d i y)
      (fun i => (hf i).neg) (fun i => (hv i).neg) i₂ (by
        intro y
        obtain ⟨a,b',c⟩ := t y
        exact ⟨_,(Phi_continuous.tendsto _).comp (((a.neg.sub_const r).div_const s).sub (c.const_add n)),
          (Phi_continuous.tendsto _).comp (((b'.neg.sub_const r).div_const s).sub (c.const_add n))⟩))
  rw [max_self] at e
  refine ⟨p,o,e,?_⟩
  intro A hA R
  have g : ∀ i, (∫ y, F i y ∂μ)/2 ≤ R i := by
    intro i
    obtain ⟨e₁,j₁⟩ := chance_equation μ (i₁ i) (mistake_ms r s (hf i) (hA i))
    obtain ⟨e₂,j₂⟩ := chance_equation μ (i₂ i) (mistake_ms r s (hf i).neg (hA i))
    have z := integral_mono (unit_integrable μ (mf i) (k i)) (j₁.add j₂)
      (shifted_slice r s b m n hs (d:=d i) (hf i) (hA i))
    rw [integral_add' j₁ j₂,← e₁,← e₂] at z
    unfold R
    generalize chance μ (fun y => m-d i y) _ = a at *
    generalize chance μ (fun y => n+d i y) _ = b' at *
    linarith only [z,le_max_left a b',le_max_right a b']
  exact ⟨g,eventually_strict _ _ _ _ p o e g⟩

end
end BeyondFit
