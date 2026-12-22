import BeyondFit.Base

/-! C.1. Conditional on the scalar normal likelihood coordinate, no
distributional claims about learned weights are needed in these steps. -/
namespace BeyondFit
open MeasureTheory Filter Topology
variable {T : Type} [Fintype T]

theorem simplex_absolute (w z : T → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hz : ∀ i, |z i| ≤ M) :
    |∑ i, w i*z i| ≤ M := by
  calc
    _ ≤ ∑ i, |w i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hz i) (hw i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

theorem separation (w z : T → ℝ) (Δ η M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hz : ∀ i, |z i| ≤ M) (hd : 0 < Δ) :
    Δ*(1-|η| *M) ≤ Δ-∑ i, w i*(Δ*η*z i) := by
  have k := mul_le_mul_of_nonneg_left (simplex_absolute w z M hw hs hz) (abs_nonneg η)
  rw [← abs_mul] at k
  have e : (∑ i, w i*(Δ*η*z i)) = Δ*η*(∑ i, w i*z i) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [e]
  nlinarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans k) hd.le]

theorem nearest (b c d x : ℝ) (hd : d ≤ c-b) :
    (|x-b| < d/2 → |x-b| < |x-c|) ∧ (|x-c| < d/2 → |x-c| < |x-b|) := by
  have h : d ≤ |x-b|+|x-c| := by linarith [le_abs_self (x-b),neg_le_abs (x-c)]
  constructor <;> intro <;> linarith

theorem midpoint_ratio (κ Z : ℝ) (hk : 0 ≤ κ) :
    min (Real.exp (-((Z+κ/2)^2)/2) / Real.exp (-(Z^2)/2))
        (Real.exp (-((Z-κ/2)^2)/2) / Real.exp (-(Z^2)/2)) =
        Real.exp (-(κ^2)/8)*Real.exp (-κ*|Z|/2) := by
  rw [← Real.exp_sub,← Real.exp_sub,← Real.exp_add]
  rcases le_total 0 Z with h|h
  · rw [abs_of_nonneg h,min_eq_left (Real.exp_le_exp.mpr (by nlinarith))]
    congr 1; ring
  · rw [abs_of_nonpos h,min_eq_right (Real.exp_le_exp.mpr (by nlinarith))]
    congr 1; ring

theorem midpoint_test (x κ : ℝ) (hk : 0 < κ) :
    Real.exp (-(x^2)/2) ≤ Real.exp (-((x-κ)^2)/2) ↔ κ/2 ≤ x := by
  rw [Real.exp_le_exp]
  constructor
  · intro h; by_contra! e; nlinarith [mul_lt_mul_of_pos_left e hk]
  · intro h; nlinarith [mul_le_mul_of_nonneg_left h hk.le]

theorem disputed (t b c : ℝ) :
    (b < t ∧ t ≤ c) ↔ (-(c-b)/2 < t-(b+c)/2 ∧ t-(b+c)/2 ≤ (c-b)/2) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem positive_dispute (t b c : ℝ) :
    (0 < t ∧ b < t ∧ t ≤ c) ↔
    (max (-(c-b)/2) (-((b+c)/2)) < t-(b+c)/2 ∧ t-(b+c)/2 ≤ (c-b)/2) := by
  rw [max_lt_iff]
  constructor
  · rintro ⟨h,k,e⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  · rintro ⟨⟨h,k⟩,e⟩; exact ⟨by linarith,by linarith,by linarith⟩

theorem forced_disagreement (t b c d τ E : ℝ) (h : t-(b+c)/2=τ+E)
    (hd : d ≤ c-b) (he : |E| < d/2-|τ|) : b < t ∧ t ≤ c := by
  rw [disputed,h]
  constructor <;> linarith [le_abs_self E,neg_le_abs E,le_abs_self τ,neg_le_abs τ]

theorem zero_effect_event (t Δ a E b : ℝ) (h : t=Δ+E) (hb : Δ-a ≤ b)
    (hE : -Δ < E ∧ E ≤ -a) : 0 < t ∧ t ≤ b := by
  obtain ⟨u,v⟩ := hE; constructor <;> linarith

theorem overlap_tail (O R W e tail ψ : ℝ) (hp : 0 ≤ ψ) (hr : 0 ≤ R)
    (hb : W ≤ e*tail) (hg : ψ*(O-W) ≤ R) :
    ψ * max 0 (O-e*tail) ≤ R := by
  rcases le_total (O-e*tail) 0 with h|h
  · rw [max_eq_left h,mul_zero]; exact hr
  · rw [max_eq_right h]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hp) hg

theorem local_scale (N T₀ Δ c σ : ℝ) (hn : 0 < N) :
    Δ * |c/√N| * √(N*T₀) / σ = Δ * |c| * √T₀ / σ := by
  rw [Real.sqrt_mul hn.le,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs := Real.sqrt_pos.mpr hn
  field_simp

/-- Common large positive shifts drive disputed overlap to zero even
if the structural targets and test distance do not change. -/
theorem shift_limit {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (t b c : Y → ℝ) (ht : Measurable t) (hc : Measurable c) :
    Tendsto (fun n : ℕ => ν.real {y | b y < t y + n ∧ t y + n ≤ c y}) atTop (𝓝 0) := by
  let S := fun n : ℕ => {y | t y + n ≤ c y}
  have hm : ∀ n, MeasurableSet (S n) := fun _ => measurableSet_le (ht.add measurable_const) hc
  have ha : Antitone S := by
    intro i j hij y hy
    change t y + (i:ℝ) ≤ c y
    exact le_trans (add_le_add_right (Nat.cast_le.mpr hij) _) hy
  have he : (⋂ n, S n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨n,hn⟩ := exists_nat_gt (c y-t y)
    have g : t y+(n:ℝ) ≤ c y := Set.mem_iInter.mp hy n
    linarith
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hm n).nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at h
  have h' : Tendsto (fun n => ν.real (S n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (a:=0) (by simp)).comp h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => measureReal_nonneg) (fun n => measureReal_mono (fun _ hx => hx.2))

end BeyondFit
