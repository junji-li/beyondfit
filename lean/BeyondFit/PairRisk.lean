import BeyondFit.Decision
import BeyondFit.Limits

namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

noncomputable def coarseRisk (r s : ℝ) (f d : Y → ℝ) (A : Set (Y × ℝ)) :=
  max (chance μ (-d) (mistake r s f A)) (chance μ d (mistake r s (-f) A))

noncomputable def signedRisk (r s : ℝ) (f v d : Y → ℝ) :=
  max (chance μ (-d) (mistake r s f (callAbove r s v)))
      (chance μ d (mistake r s (-f) (callAbove r s (-v))))

theorem floor_ms (r s : ℝ) {f d : Y → ℝ} (hf : Measurable f) (hd : Measurable d) :
    Measurable (fun y => floorRisk r s (f y) (d y)) := by
  have hp := Phi_continuous.measurable
  unfold floorRisk
  fun_prop

theorem pair_lower (r s : ℝ) (hs : 0 < s) {f d : Y → ℝ} (hf : Measurable f)
    (hd : Measurable d) {A : Set (Y × ℝ)} (ha : MeasurableSet A) :
    (∫ y, floorRisk r s (f y) (d y) ∂μ) ≤
      chance μ (-d) (mistake r s f A) + chance μ d (mistake r s (-f) A) := by
  obtain ⟨u,i⟩ := chance_equation μ hd.neg (mistake_ms r s hf ha)
  obtain ⟨w,j⟩ := chance_equation μ hd (mistake_ms r s hf.neg ha)
  rw [u,w,← integral_add i j]
  exact integral_mono (unit_integrable μ (floor_ms _ _ hf hd) fun _ => floor_unit _ _ _ _)
    (i.add j) (conditional_floor _ _ hs hf ha)

omit [MeasurableSpace Y] in
theorem signed_slice (r s : ℝ) (hs : 0 < s) (f v m : Y → ℝ) (y : Y) :
    condP m (mistake r s f (callAbove r s v)) y ≤
    |Phi ((f y-r)/s-m y) - Phi ((v y-r)/s-m y)| := by
  have g : ∀ a b : ℝ, a ≤ b →
      (normal (m y)).real {z | a < r+s*z ∧ r+s*z ≤ b} ≤
        |Phi ((a-r)/s-m y)-Phi ((b-r)/s-m y)| := by
    intro a b h
    have k : (a-r)/s ≤ (b-r)/s := by gcongr
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Phi_mono (by gcongr))),
      ← normal_interval _ _ _ k]
    refine measureReal_mono ?_
    rintro z ⟨l,u⟩
    exact ⟨(div_lt_iff₀ hs).mpr (by nlinarith),(le_div_iff₀ hs).mpr (by nlinarith)⟩
  have h : condP m (mistake r s f (callAbove r s v)) y ≤
      (normal (m y)).real {z | min (f y) (v y) < r+s*z ∧ r+s*z ≤ max (f y) (v y)} :=
    measureReal_mono (fun z hz => error_window _ _ _ (fun he => hz.2 he.symm))
  rcases le_total (f y) (v y) with k|k
  · rw [min_eq_left k,max_eq_right k] at h;exact h.trans (g _ _ k)
  · rw [min_eq_right k,max_eq_left k] at h;rw [abs_sub_comm];exact h.trans (g _ _ k)

theorem signed_vanish (r : ℝ) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (f v m : ℕ → Y → ℝ) (hf : ∀ n, Measurable (f n)) (hv : ∀ n, Measurable (v n))
    (hm : ∀ n, Measurable (m n))
    (h : ∀ y, ∃ a, Tendsto (fun n => Phi ((f n y-r)/s n-m n y)) atTop (𝓝 a) ∧
        Tendsto (fun n => Phi ((v n y-r)/s n-m n y)) atTop (𝓝 a)) :
    Tendsto (fun n => chance μ (m n) (mistake r (s n) (f n) (callAbove r (s n) (v n))))
      atTop (𝓝 0) := by
  let F := fun n y => |Phi ((f n y-r)/s n-m n y)-Phi ((v n y-r)/s n-m n y)|
  have mf : ∀ n, Measurable (F n) := by
    intro n
    have hp := Phi_continuous.measurable
    unfold F; fun_prop
  have bf : ∀ n y, F n y ∈ Icc (0:ℝ) 1 := by
    intro n y
    obtain ⟨a,b⟩ := Phi_unit ((f n y-r)/s n-m n y)
    obtain ⟨c,d⟩ := Phi_unit ((v n y-r)/s n-m n y)
    exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have t := bounded_mean μ F (fun _ => 0) mf bf measurable_const (fun _ => ⟨le_rfl,zero_le_one⟩)
    (ae_of_all μ (by
      intro y;obtain ⟨a,p,q⟩ := h y
      simpa only [sub_self,abs_zero] using (p.sub q).abs))
  rw [integral_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => measureReal_nonneg) ?_
  intro n
  obtain ⟨e,i⟩ := chance_equation μ (hm n) (mistake_ms r (s n) (hf n) (call_ms r (s n) (hv n)))
  dsimp only
  rw [e]
  exact integral_mono i (unit_integrable μ (mf n) (bf n)) (signed_slice _ _ (hs n) _ _ _)

end BeyondFit
