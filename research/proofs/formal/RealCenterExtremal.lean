import RealCenterWindow
import RealCenterMin

/-! Exact equality criteria at the free radius and at twice the free radius. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K R c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)

noncomputable def harmonic (l u : ℝ) := 2*l*u/(l+u)

theorem mean_eq (hl : 0<l) (hu : 0<u) (hx : 0<x) (hv : 0<slopeAt o a t) :
    price o a t l u x=risk o a t l u ↔ x=harmonic l u := by
  have hh : valueAt o a t x=best o a t l u ↔ x=harmonic l u := by
    unfold best valueAt Hermite.heat harmonic
    unfold slopeAt at hv
    rw [eq_div_iff (by positivity : l+u≠0)]
    constructor
    · intro hm
      apply mul_left_cancel₀ hv.ne'
      field_simp at hm
      linarith only [hm]
    intro hm
    field_simp
    linarith only [congrArg (fun z => numerator a o.n o.s t (realRow o.raw)*z) hm]
  rw [price,add_eq_left,abs_eq_zero,sub_eq_zero,hh]

theorem value_lt {y : ℝ} (hx : 0<x) (hy : x<y) (hv : 0<slopeAt o a t) :
    valueAt o a t y<valueAt o a t x :=
  add_lt_add_left (div_lt_div_of_pos_left hv hx hy) _

theorem loss_bounds (hl : 0<l) (hx : x∈Set.Icc l u) (hv : 0≤slopeAt o a t) :
    risk o a t l u≤price o a t l u x ∧ price o a t l u x≤2*risk o a t l u := by
  refine ⟨le_add_of_nonneg_right (abs_nonneg _),?_⟩
  rw [price_window.1,risk]
  have ha : valueAt o a t u≤valueAt o a t x := decreasing (hl.trans_le hx.1) hx.2 hv
  have hb : valueAt o a t x≤valueAt o a t l := decreasing hl hx.1 hv
  constructor <;> linarith only [ha,hb]

theorem loss_strict (hl : 0<l) (hx : x∈Set.Icc l u) (hv : 0<slopeAt o a t) :
    price o a t l u x<2*risk o a t l u ↔ x∈Set.Ioo l u := by
  rw [price_window.2,risk]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl
      linarith only [ha]
    rintro rfl
    linarith only [hb]
  rintro ⟨ha,hb⟩
  constructor <;> linarith only [value_lt hl ha hv,value_lt (hl.trans_le hx.1) hb hv]

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.mean_eq
#print axioms Kasumi.Condition.RealCenter.value_lt
#print axioms Kasumi.Condition.RealCenter.loss_bounds
#print axioms Kasumi.Condition.RealCenter.loss_strict
