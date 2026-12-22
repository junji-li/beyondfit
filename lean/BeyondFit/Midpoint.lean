import BeyondFit.Tilt
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y]

theorem minimum_measure (μ : Measure Y) {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) :
    μ.withDensity (fun x => ENNReal.ofReal (f x)) ⊓ μ.withDensity (fun x => ENNReal.ofReal (g x))
    = μ.withDensity (fun x => ENNReal.ofReal (min (f x) (g x))) := by
  refine le_antisymm (Measure.le_iff.mpr ?_) (le_inf
    (withDensity_mono (ae_of_all μ fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    (withDensity_mono (ae_of_all μ fun x => ENNReal.ofReal_le_ofReal (min_le_right _ _))))
  intro S hS
  let A := {x | f x ≤ g x}
  have ha : MeasurableSet A := measurableSet_le hf hg
  rw [Measure.inf_apply hS,← measure_inter_add_sdiff S ha]
  apply (sInf_le (show _ ∈ {m | ∃ t, m =
    μ.withDensity (fun x => ENNReal.ofReal (f x)) (t ∩ S) +
    μ.withDensity (fun x => ENNReal.ofReal (g x)) (tᶜ ∩ S)} from ⟨A,rfl⟩)).trans
  rw [inter_comm A,inter_comm Aᶜ,← sdiff_eq]
  rw [withDensity_apply _ (hS.inter ha),withDensity_apply _ (hS.diff ha),
      withDensity_apply _ (hS.inter ha),withDensity_apply _ (hS.diff ha)]
  apply add_le_add
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hS.inter ha)] with x hx
    rw [min_eq_left (show f x ≤ g x from hx.2)]
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hS.diff ha)] with x hx
    rw [min_eq_right (le_of_not_ge (show ¬f x ≤ g x from hx.2))]

noncomputable def weight (κ z : ℝ) := Real.exp (-(κ^2)/8)*Real.exp (-κ*|z|/2)

theorem midpoint_measure (μ : Measure Y) (κ : ℝ) (hk : 0 ≤ κ) :
    world μ (-(κ/2)) ⊓ world μ (κ/2) =
      (world μ 0).withDensity (fun p => ENNReal.ofReal (weight κ p.1.2)) := by
  have h : ∀ m, Measurable (fun x : (Y × ℝ) × ℝ => tilt m x.1.2) :=
    fun m => (tilt_meas m).comp (measurable_snd.comp measurable_fst)
  rw [world_tilt μ (-(κ/2)),world_tilt μ (κ/2),minimum_measure _ (h _) (h _)]
  apply withDensity_congr_ae
  filter_upwards with x
  simp only [tilt,sub_neg_eq_add,midpoint_ratio _ _ hk,weight]

noncomputable def psi (s a u : ℝ) := Phi ((a-u)/s)-Phi ((-a-u)/s)

def disagree (s : ℝ) (b c u : Y → ℝ) : Set (Y × ℝ) :=
  {p | b p.1 < (b p.1+c p.1)/2+u p.1+s*p.2 ∧
    (b p.1+c p.1)/2+u p.1+s*p.2 ≤ c p.1}

theorem disagree_ms (s : ℝ) {b c u : Y → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hu : Measurable u) : MeasurableSet (disagree s b c u) := by
  have h : Measurable (fun p : Y × ℝ => (b p.1+c p.1)/2+u p.1+s*p.2) := by fun_prop
  exact (measurableSet_lt (hb.comp measurable_fst) h).inter (measurableSet_le h (hc.comp measurable_fst))

omit [MeasurableSpace Y] in
theorem post_window (s : ℝ) (hs : 0 < s) (b c u : Y → ℝ) (y : Y) (h : b y ≤ c y) :
    (normal 0).real (Prod.mk y ⁻¹' disagree s b c u) = psi s ((c y-b y)/2) (u y) := by
  have e : Prod.mk y ⁻¹' disagree s b c u =
      Ioc ((-((c y-b y)/2)-u y)/s) (((c y-b y)/2-u y)/s) := by
    ext z
    change (b y < (b y+c y)/2+u y+s*z ∧ (b y+c y)/2+u y+s*z ≤ c y) ↔ _
    rw [mem_Ioc,div_lt_iff₀ hs,le_div_iff₀ hs]
    constructor <;> rintro ⟨a,d⟩ <;> constructor <;> nlinarith
  rw [e,normal_interval _ _ _ (by gcongr;linarith),sub_zero,sub_zero,psi]

theorem T3 (μ : Measure Y) (κ s : ℝ) (hk : 0 ≤ κ) (hs : 0 < s)
    {b c u : Y × ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hu : Measurable u) (h : ∀ y, b y ≤ c y) :
    (world μ (-(κ/2)) ⊓ world μ (κ/2)).real (disagree s b c u) =
    Real.exp (-(κ^2)/8) * ∫ y, Real.exp (-κ*|y.2|/2) * psi s ((c y-b y)/2) (u y)
        ∂(μ.prod (normal 0)) := by
  have m : Measurable (fun p : Y × ℝ => weight κ p.2) := by unfold weight;fun_prop
  rw [midpoint_measure μ κ hk,world,weight_slice _ _ m
      (by intro y; unfold weight;positivity) (disagree_ms s hb hc hu),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [post_window s hs _ _ _ y (h y),weight,mul_assoc]

end BeyondFit
