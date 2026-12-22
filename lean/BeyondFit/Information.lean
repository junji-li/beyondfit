import BeyondFit.Base
/-! A.3. Compatibility is indexed by parameters, even when a panel has
more than one structural interpretation. -/
namespace BeyondFit
open MeasureTheory
variable {Θ Y S D : Type}

def fiber (T : Θ → S) (b : Θ → ℝ) (s : S) : Set ℝ :=
  {x | ∃ θ, T θ = s ∧ b θ = x}

theorem coarse_union (T : Θ → S) (d : Θ → D) (b : Θ → ℝ) (s : S) :
    fiber T b s = ⋃ u, fiber (fun θ => (T θ,d θ)) b (s,u) := by
  ext x
  simp only [fiber, Set.mem_ofPred_eq, Set.mem_iUnion, Prod.mk.injEq]
  constructor
  · rintro ⟨θ,h,k⟩; exact ⟨d θ,θ,⟨h,rfl⟩,k⟩
  · rintro ⟨_,θ,⟨h,_⟩,k⟩; exact ⟨θ,h,k⟩

theorem strict_fiber (T : Θ → S) (d : Θ → D) (b : Θ → ℝ) (s : S) (u : D) :
    fiber (fun θ => (T θ,d θ)) b (s,u) ⊂ fiber T b s ↔
    ∃ x ∈ fiber T b s, ∀ θ, T θ = s → b θ = x → d θ ≠ u := by
  have hs : fiber (fun θ => (T θ,d θ)) b (s,u) ⊆ fiber T b s := by
    rintro x ⟨θ,h,k⟩; exact ⟨θ,(Prod.mk.inj h).1,k⟩
  constructor
  · intro h
    obtain ⟨x,hx,hf⟩ := Set.not_subset.mp h.2
    exact ⟨x,hx,fun θ a e f => hf ⟨θ,Prod.ext a f,e⟩⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨hs,fun he => ?_⟩
    obtain ⟨θ,hp,e⟩ := he hx
    exact h θ (Prod.mk.inj hp).1 e (Prod.mk.inj hp).2

theorem strict_endpoint (A B : Set ℝ) (a b : ℝ) (ha : IsGreatest A a)
    (hb : IsGreatest B b) (hs : B ⊆ A) : b < a ↔ a ∉ B := by
  constructor
  · exact fun h he => (not_le.mpr h) (hb.2 he)
  · intro h
    exact lt_of_le_of_ne (ha.2 (hs hb.1)) (fun he => h (he ▸ hb.1))

def projected (T : Y → S) (K : Y → Set Θ) (b : Θ → Y → ℝ) (s : S) : Set ℝ :=
  {x | ∃ y θ, T y = s ∧ θ ∈ K y ∧ b θ y = x}

theorem coverage_projection (T : Y → S) (d : Y → D) (K : Y → Set Θ)
    (b : Θ → Y → ℝ) (y : Y) (θ : Θ) (h : θ ∈ K y) :
    b θ y ∈ projected (fun z => (T z,d z)) K b (T y,d y) ∧
    projected (fun z => (T z,d z)) K b (T y,d y) ⊆ projected T K b (T y) := by
  refine ⟨⟨y,θ,rfl,h,rfl⟩,?_⟩
  rintro x ⟨z,ϑ,e,k,f⟩
  exact ⟨z,ϑ,(Prod.mk.inj e).1,k,f⟩

/-- The observed block stays fixed even for an arbitrarily prescribed B. -/
theorem invisible (h τ g b : ℝ) :
    ∃ δ : ℝ, (h+δ)+(τ-δ)=h+τ ∧ (h+δ)-g=b :=
  ⟨b+g-h,by ring,by ring⟩

/-- Support defined through positive neighbourhood probabilities. -/
theorem support_projection [MeasurableSpace Y] [TopologicalSpace S] [TopologicalSpace D]
    (μ : Measure Y) (T : Y → D) (π : D → S) (hp : Continuous π) (d : D)
    (hs : ∀ U, IsOpen U → d ∈ U → 0 < μ (T ⁻¹' U)) :
    ∀ V, IsOpen V → π d ∈ V → 0 < μ ((π ∘ T) ⁻¹' V) :=
  fun V ho hx => hs (π ⁻¹' V) (ho.preimage hp) hx

theorem posterior_loss (p : ℝ) : min p (1-p) = 1/2 - |p-1/2| := by
  rcases le_total p (1-p) with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith : p-1/2 ≤ 0)]; ring
  · rw [min_eq_right h,abs_of_nonneg (by linarith : 0 ≤ p-1/2)]; ring

theorem reject_iff (p c : ℝ) : c ≤ min p (1-p) ↔ c ≤ p ∧ p ≤ 1-c := by
  rw [le_min_iff]; constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by linarith⟩

theorem posterior_strict (a b : ℝ) :
    a+b-|a-b| = 2*min a b ∧ (0 < a+b-|a-b| ↔ 0 < a ∧ 0 < b) := by
  have h : a+b-|a-b| = 2*min a b := by
    rcases le_total a b with e|e
    · rw [min_eq_left e, abs_of_nonpos (sub_nonpos.mpr e)]; ring
    · rw [min_eq_right e, abs_of_nonneg (sub_nonneg.mpr e)]; ring
  refine ⟨h,?_⟩
  rw [h, ← lt_min_iff]; constructor <;> intro <;> linarith

/- The law μ is the refinement distribution in a fixed coarse stratum.
f is the fine posterior minus one half. -/
theorem posterior_gap [MeasurableSpace Y] (μ : Measure Y) (f : Y → ℝ)
    (hp : Integrable (fun y => max (f y) 0) μ)
    (hn : Integrable (fun y => max (-f y) 0) μ) :
    let a := ∫ y, max (f y) 0 ∂μ
    let b := ∫ y, max (-f y) 0 ∂μ
    (∫ y, |f y| ∂μ) - |∫ y, f y ∂μ| = 2 * min a b ∧
    (|∫ y, f y ∂μ| < (∫ y, |f y| ∂μ) ↔ 0 < a ∧ 0 < b) := by
  have e : (∫ y, |f y| ∂μ) = (∫ y, max (f y) 0 ∂μ) + ∫ y, max (-f y) 0 ∂μ := by
    rw [← integral_add hp hn]
    apply integral_congr_ae
    filter_upwards with y
    rcases le_total 0 (f y) with h|h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  have g : (∫ y, f y ∂μ) = (∫ y, max (f y) 0 ∂μ) - ∫ y, max (-f y) 0 ∂μ := by
    rw [← integral_sub hp hn]
    apply integral_congr_ae
    filter_upwards with y
    rcases le_total 0 (f y) with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  dsimp only
  rw [e,g,← sub_pos]
  exact posterior_strict _ _

end BeyondFit
