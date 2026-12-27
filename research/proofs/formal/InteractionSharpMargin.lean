import InteractionRegularLine

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (r t : ℝ) (u : Cross) (ha : P.α ≠ 0) (ht : t ∈ times a)
variable {δ : ℝ}

def shiftedRead (v : Channels) (d : ℝ) := (v.1,v.2+d)

theorem calibrated_gap (hv : Separated a (rawLine P T ξ t u x)) (hδ : 0 ≤ δ) :
    gap₁ (channels (shiftedRead (rawLine P T ξ t u x) δ)) (detector P T ξ ((t,x),u)) ≤
      guard a * rampCost δ := by
  have hh := sensor_bound (e:=(0,δ)) hv (u:=shiftedRead (rawLine P T ξ t u x) δ)
    (by simp [shiftedRead]) (by simp [shiftedRead,abs_of_nonneg hδ])
  simpa only [budget,zero_add] using hh

include ha ht
theorem reaches_margin (hr : r^2=1)
    (hx : x ∈ Ioo (meet a (T.points.get k) t) (outer t)) (hδ : 0 ≤ δ) :
    let e := point P (site ξ k.val) r t u x
    gap₁ (channels (shiftedRead (rawSensor P T ξ e) δ)) (detector P T ξ e) =
      guard a * rampCost δ := by
  simp only [detector,mid_value P T ξ k r t u hr ha ht hx,shiftedRead,zero_add]
  exact cost_reached _ hδ

theorem sharp_margin (hr : r^2=1) (hδ : 0 ≤ δ) :
    (∀ x ∈ Ioo (meet a (T.points.get k) t) (outer t),
      let e := point P (site ξ k.val) r t u x
      channels (shiftedRead (rawSensor P T ξ e) δ) = detector P T ξ e) ↔ δ ≤ 1/2 := by
  constructor
  · intro hz
    by_contra! he
    obtain ⟨_,_,hm,_⟩ := Buried.partition (ok T k) ht
    obtain ⟨x,hx⟩ := exists_between hm
    have hp := reaches_margin P T ξ k r t u ha ht hr (x:=x) hx hδ
    dsimp only at hp
    rw [hz x hx] at hp
    have hpos := mul_pos (guard_pos a) (band_large he)
    simp only [gap₁,sub_self,abs_zero,add_zero] at hp
    exact hpos.ne hp
  intro he x hx
  have hd : |δ|≤1/2 := (abs_of_nonneg hδ).trans_le he
  simp only [detector,mid_value P T ξ k r t u hr ha ht hx,shiftedRead,zero_add,channels,
    quiet_selector hd,quiet_selector (by norm_num : |(0:ℝ)|≤1/2)]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.calibrated_gap
#print axioms Kasumi.Interaction.reaches_margin
#print axioms Kasumi.Interaction.sharp_margin
