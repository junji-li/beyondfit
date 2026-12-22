import BeyondFit.Rules
namespace BeyondFit
open MeasureTheory Filter Topology Set

def inside (D X Q r M P R : ℝ) := |M-D| ≤ r ∧ |P-X| ≤ r ∧ |R-Q| ≤ r

/-- In reflected coordinates this includes both endpoints and all
independently allowed missing-block deviations, with weights held fixed. -/
def failsBox (D X Q r γ δ Γ k : ℝ) : Prop :=
  ∃ M P R : ℝ, inside D X Q r M P R ∧
    visible M P R (fit D X γ) (fit D Q δ) - Γ ≤ k

theorem uniform_box {D X Q r : ℕ → ℝ} {m x q γ δ Γ k : ℝ}
    (hd : Tendsto D atTop (𝓝 m)) (hx : Tendsto X atTop (𝓝 x))
    (hq : Tendsto Q atTop (𝓝 q)) (hm : 0 < m) (hg : 0 < γ) (hδ : 0 < δ)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ n, 0 ≤ r n)
    (h : k < visible m x q (fit m x γ) (fit m q δ)-Γ) :
    ∀ᶠ n in atTop, ¬ failsBox (D n) (X n) (Q n) (r n) γ δ Γ k := by
  classical
  have e : ∀ n, ∃ M P R, inside (D n) (X n) (Q n) (r n) M P R ∧
      (failsBox (D n) (X n) (Q n) (r n) γ δ Γ k →
       visible M P R (fit (D n) (X n) γ) (fit (D n) (Q n) δ)-Γ ≤ k) := by
    intro n
    by_cases g : failsBox (D n) (X n) (Q n) (r n) γ δ Γ k
    · obtain ⟨M,P,R,s,u⟩ := g
      exact ⟨M,P,R,s,fun _ => u⟩
    · exact ⟨D n,X n,Q n,by simp [inside,hn n],fun z => False.elim (g z)⟩
  choose M P R hs u using e
  have t := endpoint_limit (Γ:=-Γ) (M:=M) (P:=P) (R:=R) hd hx hq hm hg hδ hr
    (Eventually.of_forall hs)
  simp only [← sub_eq_add_neg] at t
  filter_upwards [t.eventually_const_lt h] with n hn'
  exact fun z => not_le.mpr hn' (u n z)

theorem T2_G_signed {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (D X Q g : ℕ → Y → ℝ) (r : ℕ → ℝ) {m x q γ δ Γ j k t s : ℝ}
    (hd : ∀ y, Tendsto (fun n => D n y) atTop (𝓝 m))
    (hx : ∀ y, Tendsto (fun n => X n y) atTop (𝓝 x))
    (hq : ∀ y, Tendsto (fun n => Q n y) atTop (𝓝 q))
    (hm : 0 < m) (hg : 0 < γ) (hδ : 0 < δ) (hs : 0 < s)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ n, 0 ≤ r n)
    (mg : ∀ n, Measurable (g n)) (tg : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 0))
    (hj : 0 < j) (hk : j < k) (h : k < visible m x q (fit m x γ) (fit m q δ)-Γ)
    (me : ∀ n, MeasurableSet {y | failsBox (D n y) (X n y) (Q n y) (r n) γ δ Γ k}) :
    let J : Set (Y × ℝ) := Prod.snd ⁻¹' Icc ((j-t)/s) ((k-t)/s)
    let E := fun n => {p : Y × ℝ | ∃ M P R a : ℝ, |a| ≤ Γ ∧
       inside (D n p.1) (X n p.1) (Q n p.1) (r n) M P R ∧
       let B := visible M P R (fit (D n p.1) (X n p.1) γ) (fit (D n p.1) (Q n p.1) δ)
       (B+a ≤ t+s*p.2 ∨ t+s*p.2 ≤ -B+a)}
    Tendsto (fun n => chance μ (g n) (E n ∩ J)/chance μ (g n) J) atTop (𝓝 0) := by
  intro J E
  apply selected_failure μ g mg tg (measurableSet_Icc.preimage measurable_snd)
    (chosen_prob μ _ _ (by gcongr)).1 _ me
    (fun y => uniform_box (hd y) (hx y) (hq y) hm hg hδ hr hn h)
  rintro n p ⟨⟨M,P,R,a,ha,b,e⟩,l,u⟩
  have c := (div_le_iff₀ hs).mp l
  have d := (le_div_iff₀ hs).mp u
  refine ⟨M,P,R,b,?_⟩
  rcases abs_le.mp ha with ⟨a₁,a₂⟩
  rcases e with g'|g' <;> nlinarith

end BeyondFit
