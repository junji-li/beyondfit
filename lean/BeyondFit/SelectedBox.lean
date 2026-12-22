import BeyondFit.Selection
import BeyondFit.Bounds
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

theorem box_track {x z r : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a))
    (hr : Tendsto r atTop (𝓝 0)) (hz : ∀ᶠ i in atTop, |z i-x i| ≤ r i) :
    Tendsto z atTop (𝓝 a) := by
  have p := h.sub hr
  have q := h.add hr
  rw [sub_zero] at p
  rw [add_zero] at q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' p q
    (hz.mono fun i e => by linarith [(abs_le.mp e).1])
    (hz.mono fun i e => by linarith [(abs_le.mp e).2])

theorem endpoint_limit {D X Q M P R r : ℕ → ℝ} {m x q γ δ Γ : ℝ}
    (hd : Tendsto D atTop (𝓝 m)) (hx : Tendsto X atTop (𝓝 x))
    (hq : Tendsto Q atTop (𝓝 q)) (hm : 0 < m) (hg : 0 < γ) (hδ : 0 < δ)
    (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |M n-D n| ≤ r n ∧ |P n-X n| ≤ r n ∧ |R n-Q n| ≤ r n) :
    Tendsto (fun n => visible (M n) (P n) (R n) (fit (D n) (X n) γ) (fit (D n) (Q n) δ) + Γ)
      atTop (𝓝 (visible m x q (fit m x γ) (fit m q δ)+Γ)) := by
  have a := box_track hd hr (h.mono fun _ e => e.1)
  have b := box_track hx hr (h.mono fun _ e => e.2.1)
  have c := box_track hq hr (h.mono fun _ e => e.2.2)
  exact (((b.sub (a.mul (fit_limit hd hx hg))).mul
    (c.sub (a.mul (fit_limit hd hq hδ)))).div a hm.ne').add_const _

theorem chosen_prob (L U : ℝ) (h : L < U) :
    0 < chance μ 0 (Prod.snd ⁻¹' Icc L U) ∧
    chance μ 0 (Prod.snd ⁻¹' Icc L U) = Phi U - Phi L := by
  have e : chance μ 0 (Prod.snd ⁻¹' Icc L U) = (normal 0).real (Ioc L U) := by
    unfold chance
    simp only [Pi.zero_apply,add_zero,Prod.mk.eta,preimage_id']
    rw [marginal_second μ _ measurableSet_Icc]
    apply le_antisymm
    · have g := measureReal_union_le (μ:=normal 0) (Ioc L U) {L}
      rw [Ioc_union_left h.le,show (normal 0).real {L}=0 by rw [measureReal_def,normal_null];rfl,
        add_zero] at g
      exact g
    · exact measureReal_mono Ioc_subset_Icc_self
  rw [e]
  exact ⟨gaussian_positive _ _ _ h,by rw [normal_interval _ _ _ h.le,sub_zero,sub_zero]⟩

theorem selected_failure (m : ℕ → Y → ℝ) (hm : ∀ n, Measurable (m n))
    (h : ∀ y, Tendsto (fun n => m n y) atTop (𝓝 0))
    {J : Set (Y × ℝ)} (hj : MeasurableSet J) (hp : 0 < chance μ 0 J)
    (bad : ℕ → Set Y) (hb : ∀ n, MeasurableSet (bad n))
    (e : ∀ y, ∀ᶠ n in atTop, y ∉ bad n) (E : ℕ → Set (Y × ℝ))
    (sub : ∀ n, E n ∩ J ⊆ Prod.fst ⁻¹' bad n) :
    Tendsto (fun n => chance μ (m n) (E n ∩ J)/chance μ (m n) J) atTop (𝓝 0) := by
  classical
  let G := fun n => (bad n).indicator (fun _ => (1:ℝ))
  have t := bounded_mean μ G (fun _ => 0) (fun n => measurable_const.indicator (hb n))
    (by intro n y;by_cases u : y ∈ bad n <;> simp [G,u]) measurable_const
    (fun _ => ⟨le_rfl,zero_le_one⟩) (ae_of_all μ (by
      intro y;apply tendsto_const_nhds.congr'
      filter_upwards [e y] with n hn
      simp [G,hn]))
  rw [integral_zero] at t
  apply selected_limit _ (chance_limit μ m hm h hj) hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => measureReal_nonneg) ?_
  intro n
  change _ ≤ ∫ y, G n y ∂μ
  have eq : (∫ y, G n y ∂μ) = μ.real (bad n) := (indicator_mass μ (hb n)).2
  rw [eq,← (measurePreserving_fst (μ:=μ) (ν:=normal 0)).measureReal_preimage (hb n).nullMeasurableSet]
  exact measureReal_mono (fun p a => @sub n (p.1,p.2 + m n p.1) a)

end BeyondFit
