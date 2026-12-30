import ImpactSweepBound
import ImpactPolicy

/-! Arbitrary adaptive measurements of the transmitted pressure,
with deterministic errors. Requests belong to a prescribed impedance
interval. A policy can use real-valued results and unbounded depth
but must terminate for every sequence of results. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

abbrev Interval (k : ℝ) := ↥(Icc (1:ℝ) k)

def Reports (o : Shot) (L : Load) (a : Fluid) {k : ℝ} (e y : ℝ) :
    Shot.Policy (Interval k) → Prop
  | .report x => y = x
  | .measure i next => ∃ x, |x-swept o L a i.val| ≤ e ∧ Reports o L a e y (next x)

def Safe (o : Shot) (L : Load) {k : ℝ} (e r : ℝ) (D : Shot.Policy (Interval k)) :=
  ∀ a, Fits o a → ∀ y, Reports o L a e y D → |y-a.heat o.d| ≤ r

def rangeCenter (s : Set ℝ) := (sInf s + sSup s)/2

theorem center_interval {s : Set ℝ} {x r : ℝ} (hx : x ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, b-a ≤ 2*r) : |rangeCenter s-x| ≤ r := by
  have hi : BddBelow s := ⟨x-2*r,fun a ha => sub_le_comm.mp (h a ha x hx)⟩
  have hs : BddAbove s := ⟨2*r+x,fun b hb => sub_le_iff_le_add.mp (h x hx b hb)⟩
  have he : sSup s-2*r ≤ sInf s := by
    apply le_csInf ⟨x,hx⟩
    intro a ha
    apply sub_le_iff_le_add.mpr
    exact csSup_le ⟨x,hx⟩ (fun b hb => by linarith only [h a ha b hb])
  rw [rangeCenter,abs_le]
  have hx₁ := csInf_le hi hx
  have hx₂ := le_csSup hs hx
  constructor <;> linarith only [hx₁,hx₂,he]

variable {o : Shot} {a b : Fluid} {L : Load} {k e r : ℝ}

theorem reports_exist (o : Shot) (L : Load) (a : Fluid) (he : 0 ≤ e)
    (D : Shot.Policy (Interval k)) : ∃ y, Reports o L a e y D := by
  induction D with
  | report x => exact ⟨x,rfl⟩
  | measure i next ih =>
    obtain ⟨y,h⟩ := ih (swept o L a i.val)
    exact ⟨_,_,by simpa using he,h⟩

theorem shared_output (D : Shot.Policy (Interval k))
    (h : ∀ u ∈ Icc (1:ℝ) k, |swept o L b u-swept o L a u| ≤ 2*e) :
    ∃ y, Reports o L a e y D ∧ Reports o L b e y D := by
  induction D with
  | report x => exact ⟨x,rfl,rfl⟩
  | measure i next ih =>
    let m := (swept o L a i.val + swept o L b i.val)/2
    obtain ⟨y,h₁,h₂⟩ := ih m
    obtain ⟨hl,hr⟩ := abs_le.mp (h i.val i.property)
    refine ⟨y,⟨m,?_,h₁⟩,⟨m,?_,h₂⟩⟩ <;> unfold m <;> rw [abs_le] <;>
      constructor <;> linarith only [hl,hr]

theorem price_floor (ha : Fits o a) (hb : Fits o b) {D : Shot.Policy (Interval k)}
    (h : ∀ u ∈ Icc (1:ℝ) k, |swept o L b u-swept o L a u| ≤ 2*e)
    (safe : Safe o L e r D) : b.heat o.d-a.heat o.d ≤ 2*r := by
  obtain ⟨y,h₁,h₂⟩ := shared_output D h
  linarith only [(abs_le.mp (safe a ha y h₁)).2,(abs_le.mp (safe b hb y h₂)).1]

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.center_interval
#print axioms Kasumi.Impact.Echo.reports_exist
#print axioms Kasumi.Impact.Echo.shared_output
#print axioms Kasumi.Impact.Echo.price_floor
