import BuriedWeakAperture

/-! The weak signal is exactly an affine transform of one measured effective-pressure integral or the slope of two. The latter identity removes a common additive bias. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (k : Index T) (B : Rect) (r : ℝ) (t₀ t₁ : ℝ)

def normalizePressure (a : Range) (L : I → ℝ) (i : I) (t l v : ℝ) :=
  (v-j i*l)/(2*lag a t)-j i-L i

def normalizeNoise (a : Range) (t e : ℝ) := e/(2*lag a t)

theorem positive_factor (h : t ∈ times a) : 0 < 2*lag a t := by
  unfold lag
  linarith only [window_pos a,h.1]

variable {t₀ t₁} (hc : Continuous P.b) (hr : r^2=1) (ht : t₀ < t₁)
    (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B) (i : I)
    (z l : ℝ) (hl : 1/4 ≤ l) (hh : l ≤ 2)
include hc hr ht hj hb hl hh

theorem snapshot_signal (hy : t ∈ times a) :
    normalizePressure a P.L i t l (measurePressure P T ξ r t z l i k.val) =
      signal P T ξ B r t₀ t₁ i .internal k.val := by
  rw [aperture_exact P T ξ k r hr hy z l hl hh i,internal_signal P T ξ k B r hc hr ht hj hb]
  have h₁ : 0 < lag a t := by linarith only [positive_factor hy]
  unfold normalizePressure output
  field_simp
  ring

theorem snapshot_error (hy : t ∈ times a) (v e : ℝ) :
    |v-measurePressure P T ξ r t z l i k.val| ≤ e ↔
      |normalizePressure a P.L i t l v - signal P T ξ B r t₀ t₁ i .internal k.val| ≤
        normalizeNoise a t e := by
  have hf := positive_factor hy
  rw [←snapshot_signal P T ξ k B r hc hr ht hj hb i z l hl hh hy,
    normalizePressure,normalizePressure,sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hf,
    normalizeNoise,div_le_div_iff_of_pos_right hf]

theorem two_snapshots :
    (measurePressure P T ξ r t₁ z l i k.val - measurePressure P T ξ r t₀ z l i k.val) /
      (t₁-t₀) - j i - P.L i = signal P T ξ B r t₀ t₁ i .internal k.val := by
  rw [aperture_exact P T ξ k r hr (hj (right_mem_Icc.mpr ht.le)) z l hl hh i,
    aperture_exact P T ξ k r hr (hj (left_mem_Icc.mpr ht.le)) z l hl hh i,
    internal_signal P T ξ k B r hc hr ht hj hb]
  have hd := sub_pos.mpr ht
  unfold lag output
  field_simp
  ring

theorem physical_error (hy : t ∈ times a) (v e : ℝ) :
    |v-physicalReading P T ξ r t z l i k.val| ≤ e ↔
      |normalizePressure a P.L i t l (v+l*P.L i) -
        signal P T ξ B r t₀ t₁ i .internal k.val| ≤ normalizeNoise a t e := by
  rw [←snapshot_error P T ξ k B r hc hr ht hj hb i z l hl hh hy,
    ←physical_aperture P T ξ k r hr hy z l hl hh,add_sub_add_right_eq_sub]

theorem offset_cancels (d : ℝ) :
    ((physicalReading P T ξ r t₁ z l i k.val + d) -
      (physicalReading P T ξ r t₀ z l i k.val + d)) /
      (t₁-t₀) - j i - P.L i = signal P T ξ B r t₀ t₁ i .internal k.val := by
  have he := two_snapshots P T ξ k B r hc hr ht hj hb i z l hl hh
  rw [←physical_aperture P T ξ k r hr (hj (right_mem_Icc.mpr ht.le)) z l hl hh,
    ←physical_aperture P T ξ k r hr (hj (left_mem_Icc.mpr ht.le)) z l hl hh,
    add_sub_add_right_eq_sub] at he
  rw [add_sub_add_right_eq_sub]
  exact he

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.positive_factor
#print axioms Kasumi.BuriedWeak.snapshot_signal
#print axioms Kasumi.BuriedWeak.snapshot_error
#print axioms Kasumi.BuriedWeak.two_snapshots
#print axioms Kasumi.BuriedWeak.physical_error
#print axioms Kasumi.BuriedWeak.offset_cancels
