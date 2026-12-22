import BeyondFit.Quant
namespace BeyondFit

theorem tight_box (D X Q : ℝ) (hd : |D-1| ≤ 0.002) (hx : |X-0.5| ≤ 0.002)
    (hq : |Q-0.5| ≤ 0.002) :
    let a := fit D X 2
    let l := fit D Q 2
    |forecast D X Q a l-3/16| ≤ 0.0017 ∧ 0.0605 ≤ visible 1 0.5 0.5 a l ∧
    |visible D X Q a l - visible 1 0.5 0.5 a l| ≤ 0.0017 := by
  intro a l
  have ha : |a-0.25| ≤ 0.001001 ∧ |a| ≤ 0.255 := fit_box _ _ hd hx
  have hl : |l-0.25| ≤ 0.001001 ∧ |l| ≤ 0.255 := fit_box _ _ hd hq
  have da := abs_le.mp ha.1
  have dl := abs_le.mp hl.1
  have p := abs_le.mp (product_bound ha.2 hq)
  have q := abs_le.mp (product_bound hl.2 hx)
  have r := abs_le.mp (product_bound hd (product_bound ha.2 hl.2))
  have z := abs_le.mp (product_bound ha.1 hl.1)
  have ge : |forecast D X Q a l-3/16| ≤ 0.0017 := by
    unfold forecast;rw [abs_le];constructor <;> linarith
  refine ⟨ge,(good_box _ _ _ hd hx hq).2.1,?_⟩
  have t : ∀ y d : ℝ, |y-0.5| ≤ 0.002 → |d| ≤ 0.255 →
      |y-D*d-(0.5-d)| ≤ 0.00251 := by
    intro y d u v
    have e := abs_le.mp (product_bound hd v)
    rw [abs_le];constructor <;> linarith [abs_le.mp u]
  have u := t X a hx ha.2
  have v := t Q l hq hl.2
  have aa : |0.5-a| ≤ 0.252 := by rw [abs_le];constructor <;> linarith
  have ll : |0.5-l| ≤ 0.252 := by rw [abs_le];constructor <;> linarith
  have lq : |Q-D*l| ≤ 0.255 := by rw [abs_le];constructor <;> linarith [abs_le.mp v]
  have g := abs_le.mp (product_bound u lq)
  have j := abs_le.mp (product_bound aa v)
  have k := abs_le.mp (product_bound hd (product_bound aa ll))
  have h := abs_le.mp hd
  have dp : 0 < D := by linarith
  unfold visible
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ dp];linarith
  · rw [sub_le_comm,le_div_iff₀ dp];linarith

end BeyondFit
