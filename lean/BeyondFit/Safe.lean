import BeyondFit.Certification
namespace BeyondFit
open MeasureTheory Set Filter Topology

theorem call_probability {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {m v : Y → ℝ} (hm : Measurable m) (hv : Measurable v)
    (r s : ℝ) (hs : 0 < s) :
    chance μ m (callAbove r s v) = ∫ y, 1-Phi ((v y-r)/s-m y) ∂μ := by
  rw [(chance_equation μ hm (call_ms r s hv)).1]
  apply integral_congr_ae
  filter_upwards with y
  have e : Prod.mk y ⁻¹' callAbove r s v = (Iic ((v y-r)/s))ᶜ := by
    ext z
    change v y < r+s*z ↔ _
    rw [mem_compl_iff,mem_Iic,not_le,div_lt_iff₀ hs]
    constructor <;> intro <;> nlinarith
  rw [condP,e,probReal_compl_eq_one_sub measurableSet_Iic,lower_mass]

/-- The event is joint: the report is positive, the signed rule certifies,
and the safe-world structural label is one. -/
theorem iid_signed_success (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (h : Tendsto ε atTop (𝓝 0)) :
    let s := fun n => 3/2*ε n
    let d := standardized cellsDraw ε s
    let f := truth cellsDraw ε
    let v := plug cellsDraw ε
    let k := fun n y => max 0 (max (-v n y) (-f n y))
    Tendsto (fun n => chance gauss₃ (d n) (callAbove (1/32) (s n) (k n))) atTop (𝓝 1) := by
  intro s d f v k
  have M := training_ms cellsDraw ε s
  have mk : ∀ n, Measurable (k n) := fun n =>
    measurable_const.max ((M n).2.1.neg.max (M n).1.neg)
  have md : ∀ n, Measurable (d n) := fun n => (M n).2.2.1
  have hs : ∀ n, 0 < s n := fun n => mul_pos (by norm_num) (hp n)
  have ts : Tendsto s atTop (𝓝 0) := by unfold s;simpa using h.const_mul (3/2)
  have hi := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ts,Eventually.of_forall hs⟩ : Tendsto s atTop (𝓝[>] 0))
  let F := fun n y => 1-Phi ((k n y-1/32)/s n-d n y)
  have mf : ∀ n, Measurable (F n) := by
    intro n;have := Phi_continuous.measurable;unfold F;fun_prop
  have bf : ∀ n y, F n y ∈ Icc (0:ℝ) 1 := by
    intro n y;unfold F;rw [← Phi_symm];exact Phi_unit _
  have t := bounded_mean gauss₃ F (fun _ => 1) mf bf measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩) (ae_of_all _ (by
      intro y
      obtain ⟨a,b,_⟩ := training_limit cellsDraw ε h y
      have e : Tendsto (fun n => k n y) atTop (𝓝 0) := by
        have g := (tendsto_const_nhds (x:=(0:ℝ))).max (b.neg.max a.neg)
        rw [max_self,max_eq_left (by norm_num : -((1:ℝ)/16) ≤ 0)] at g
        exact g
      have u := ((e.sub_const (1/32)).neg_mul_atTop (by norm_num) hi).atBot_add
        (standardized_limit cellsDraw ε hp h y).neg
      have l := (tendsto_const_nhds (x:=(1:ℝ))).sub (Phi_bot.comp u)
      rw [sub_zero] at l
      unfold F
      simp only [div_eq_mul_inv,sub_eq_add_neg]
      exact l))
  rw [integral_const,probReal_univ,one_smul] at t
  simp_rw [call_probability gauss₃ (md _) (mk _) _ _ (hs _)]
  exact t

end BeyondFit
