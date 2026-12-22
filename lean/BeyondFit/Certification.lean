import BeyondFit.IIDResult
namespace BeyondFit
open MeasureTheory Set Filter Topology

variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
def falseCall (r s : ℝ) (f : Y → ℝ) (A : Set (Y × ℝ)) : Set (Y × ℝ) :=
  {p | p ∈ A ∧ 0 < r+s*p.2 ∧ r+s*p.2 ≤ f p.1}

theorem cert_bound (r s : ℝ) (hs : 0 < s) {f d : Y → ℝ}
    (hf : Measurable f) (hd : Measurable d) {A : Set (Y × ℝ)} (ha : MeasurableSet A) :
    (∫ y, floorRisk r s (max (f y) 0) (d y) ∂μ) ≤
      chance μ (-d) (falseCall r s f A) + (1-chance μ d A) := by
  let B := A ∪ callAbove r s f
  let g := fun y => max (f y) 0
  have h : MeasurableSet B := ha.union (call_ms _ _ hf)
  have m : Measurable g := hf.max measurable_const
  have k : mistake r s g B ⊆ falseCall r s f A := by
    intro p hp
    obtain ⟨e,q⟩ := hp
    have v : r+s*p.2 ≤ f p.1 := by
      by_contra! u
      exact q (iff_of_true (Or.inr u) (max_lt u e))
    have j : p ∈ B := by
      by_contra w
      exact q (iff_of_false w (not_lt.mpr (v.trans (le_max_left _ _))))
    exact ⟨j.resolve_right (not_lt.mpr v),e,v⟩
  have l : mistake r s (-g) B ⊆ Aᶜ := by
    intro p hp a
    exact hp.2 (iff_of_true (Or.inl a) ((neg_nonpos.mpr (le_max_right _ _)).trans_lt hp.1))
  have eq : chance μ d Aᶜ = 1-chance μ d A := by
    unfold chance
    rw [preimage_compl]
    exact probReal_compl_eq_one_sub (ha.preimage
      (measurable_fst.prodMk (measurable_snd.add (hd.comp measurable_fst))))
  rw [← eq]
  exact (pair_lower μ r s hs m hd h).trans
    (add_le_add (measureReal_mono (preimage_mono k)) (measureReal_mono (preimage_mono l)))

theorem iid_certification (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (h : Tendsto ε atTop (𝓝 0))
    (ξ δ : ℝ) (hδ : 0 < δ) :
    let s := fun n => 3/2*ε n
    let f := truth cellsDraw ε
    let d := standardized cellsDraw ε s
    ∀ᶠ n in atTop, ∀ A : Set (Triple ℝ × ℝ), MeasurableSet A →
      chance gauss₃ (-(d n)) (falseCall (1/32) (s n) (f n) A) ≤ ξ →
      chance gauss₃ (d n) A ≤ 1-2*qStar+ξ+δ := by
  intro s f d
  have M := training_ms cellsDraw ε s
  have k : ∀ i, 0 < s i := fun i => mul_pos (by norm_num) (hp i)
  have t := T2_shrinking gauss₃ (1/32) (1/16) (by norm_num) (by norm_num) s k
    (by unfold s;simpa using h.const_mul (3/2)) (fun n y => max (f n y) 0)
    (plug cellsDraw ε) d (gradient cellsDraw) (M 0).2.2.2
    (fun n => (M n).1.max measurable_const) (fun n => (M n).2.1) (fun n => (M n).2.2.1)
    (by intro y
        obtain ⟨a,b,_⟩ := training_limit cellsDraw ε h y
        refine ⟨?_,b,standardized_limit _ _ hp h y⟩
        have z := a.max (tendsto_const_nhds (x:=(0:ℝ)))
        rw [max_eq_left (by norm_num : (0:ℝ) ≤ 1/16)] at z
        exact z)
  rw [half_overlap] at t
  filter_upwards [t.2.1.eventually_const_lt (show 2*qStar-δ < 2*qStar by linarith)] with n hn
  intro A ha hx
  have z := hn.trans_le (cert_bound gauss₃ (1/32) _ (k n) (M n).1 (M n).2.2.1 ha)
  change 2*qStar-δ < chance gauss₃ (-(d n)) (falseCall (1/32) (s n) (f n) A) +
    (1-chance gauss₃ (d n) A) at z
  linarith

end BeyondFit
