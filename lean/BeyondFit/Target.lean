import BeyondFit.Regression
namespace BeyondFit
open Finset
variable {I T K : Type} [Fintype I] [Fintype T] [Fintype K]

theorem mean_treatment (S : Finset I) (J : Finset T) (w : I → ℝ) (v : T → ℝ)
    (a : ∀ i ∈ S, w i = (S.card:ℝ)⁻¹) (b : ∀ j ∈ J, v j = (J.card:ℝ)⁻¹)
    (τ : I → T → ℝ) [DecidableEq I] [DecidableEq T] :
    contrast w v (fun i j => if i ∈ S ∧ j ∈ J then τ i j else 0) =
      (∑ i ∈ S, ∑ j ∈ J, τ i j) / (S.card * (J.card:ℝ)) := by
  rw [contrast,div_eq_mul_inv,mul_inv,Finset.sum_mul]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ S)
  · intro i hi
    have g := (Finset.mem_sdiff.mp hi).2
    simp [g]
  · intro i hi
    rw [a i hi,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_subset_zero_on_sdiff (Finset.subset_univ J)
    · intro j hj
      have g := (Finset.mem_sdiff.mp hj).2
      simp [g]
    · intro j hj;rw [if_pos ⟨hi,hj⟩,b j hj];ring

theorem G1 [DecidableEq I] [DecidableEq T] (S : Finset I) (J : Finset T)
    (w : I → ℝ) (v : T → ℝ) (a : I → ℝ) (b : T → ℝ) (A : I → K → ℝ)
    (F : T → K → ℝ) (ε τ : I → T → ℝ)
    (hw : ∑ i, w i = 0) (hv : ∑ j, v j = 0)
    (hs : ∀ i ∈ S, w i = (S.card:ℝ)⁻¹) (hj : ∀ j ∈ J, v j = (J.card:ℝ)⁻¹) :
    let Y := fun i j => a i + b j + (∑ k, A i k * F j k) + ε i j +
      (if i ∈ S ∧ j ∈ J then τ i j else 0)
    contrast w v Y - (∑ i ∈ S, ∑ j ∈ J, τ i j)/(S.card*(J.card:ℝ)) =
      (∑ k, (∑ i, w i*A i k)*(∑ j, v j*F j k)) + contrast w v ε := by
  rw [← mean_treatment S J w v hs hj τ]
  exact exact_panel _ _ _ _ _ _ _ _ hw hv

theorem normalized_weight {w D : I → ℝ} {d : ℝ}
    (hw : ∑ i, w i = 1) (hd : ∑ i, w i*D i = d)
    (S : Finset I) (hs : ∀ i ∈ S, D i = 1 ∧ w i = d/S.card) (hp : 0 < d) (hu : d < 1) :
    let u := fun i => w i*(D i-d)/(d*(1-d))
    (∑ i, u i) = 0 ∧ ∀ i ∈ S, u i = (S.card:ℝ)⁻¹ := by
  intro u
  constructor
  · unfold u;rw [← Finset.sum_div,centered_sum w D d hw hd,zero_div]
  · intro i hi
    have a := sub_pos.mpr hu
    unfold u
    rw [(hs i hi).1,(hs i hi).2]
    have c : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
    field_simp

theorem normalize_contrast (w : I → ℝ) (v : T → ℝ) (Y : I → T → ℝ) (d p : ℝ) :
    contrast w v Y/(d*p) = contrast (fun i => w i/d) (fun j => v j/p) Y := by
  simp only [contrast,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros;ring

end BeyondFit
