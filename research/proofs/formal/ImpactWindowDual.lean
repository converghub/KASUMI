import ImpactWindowSpectrum

/-! Sharp price of a linear combination of a caloric signal and a transverse stiffness. The latter must have zero coefficient unless shear measurements accumulate at zero. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

open Reinforced (Accumulates Survey minimumResponse)
variable {r : Rig} {T : Set ℝ} {α : Type} {w ε : ℝ} {S : Material}
variable (plan : Dossier r T → Survey α)

open Kasumi.Impact.Envelope Film

theorem ray_bound (r : Rig) (T : Set ℝ) (b c e : ℝ) :
    (∀ L, Allowed r T L → |c+b*L| ≤ e) ↔
    |c+b*minimumResponse r| ≤ e ∧ (b = 0 ∨ Accumulates T 0) := by
  constructor
  · intro h
    let m := minimumResponse r
    have hm : |c+b*m| ≤ e := h _ ⟨le_rfl,fun _ => rfl⟩
    refine ⟨hm,?_⟩
    by_contra! hn
    have he := (abs_nonneg _).trans hm
    have hb := abs_pos.mpr hn.1
    let d := (e+e+1) / |b|
    have hd : 0 < d := div_pos (by linarith) hb
    have hu := h (m+d) ⟨le_add_of_nonneg_right hd.le,fun ht => (hn.2 ht).elim⟩
    have hx := (abs_sub (c+b*(m+d)) (c+b*m)).trans (add_le_add hu hm)
    rw [show (c+b*(m+d)) - (c+b*m) = b*d by ring,abs_mul,abs_of_pos hd,
      show |b| * d = e+e+1 from mul_div_cancel₀ _ hb.ne'] at hx
    linarith
  rintro ⟨h,hb|ht⟩ L hL
  · simpa [hb] using h
  rw [hL.2 ht]
  exact h

theorem rectangle_bound (r : Rig) (T : Set ℝ) (a b c e : ℝ) :
    (∀ q ∈ Ioo 0 (cap r), ∀ L, Allowed r T L → |a*q+c+b*L| ≤ e) ↔
      (b = 0 ∨ Accumulates T 0) ∧
      |a*(cap r/2)+c+b*minimumResponse r| + |a| * (cap r/2) ≤ e := by
  have h := affine_spread (cap_pos r).le a (c+b*minimumResponse r) e
  rw [spread,if_neg (cap_pos r).ne,zero_add,sub_zero] at h
  simp only [ray_bound r T b _ e]
  simp only [add_assoc] at h ⊢
  rw [←h]
  have hp := cap_pos r
  exact ⟨fun H => ⟨(H _ ⟨half_pos hp,half_lt_self hp⟩).2,fun q hq => (H q hq).1⟩,
    fun ⟨hb,he⟩ q hq => ⟨he q hq,hb⟩⟩

theorem dual_bound (r : Rig) (T : Set ℝ) (a b c D u v z y e : ℝ) {R U : ℝ}
    (hr : 0 ≤ R) (hu : 0 ≤ U) :
    (∀ q ∈ Ioo 0 (cap r), ∀ L, Allowed r T L → ∀ i j k, CoupledErrors D R U i j k →
      |a*q+c+b*L+u*i+v*j+z*k-y| ≤ e) ↔
      (b = 0 ∨ Accumulates T 0) ∧
      |a*(cap r/2)+c+b*minimumResponse r+u*D-y| +
        (|a| * (cap r/2) + Film.margin R U u v z) ≤ e := by
  have h (q L : ℝ) : a*q+c+b*L+u*D-y = a*q+(c+u*D-y)+b*L := by ring
  simp only [signed_spread D R U u v z _ y e hr hu,h,←le_sub_iff_add_le]
  rw [rectangle_bound,le_sub_iff_add_le,le_sub_iff_add_le,add_assoc]

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.ray_bound
#print axioms Kasumi.Impact.Atlas.Rail.Window.rectangle_bound
#print axioms Kasumi.Impact.Atlas.Rail.Window.dual_bound
