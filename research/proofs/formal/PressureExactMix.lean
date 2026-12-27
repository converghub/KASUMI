import PressureExactFastPressure

/-! Assemble a packet from the final report. Reuse the primal vector for an outward slope and perform only one additional pressure solve when cancellation is needed. -/
namespace Kasumi.PressureExact
open PressureWork

def inward (w : Window) (d : ℚ) : Bool :=
  decide ((0<d ∧ w.high<1) ∨ (d<0 ∧ 0<w.low))

theorem tilt_formula (o : Reader) (w : Window) (d : ℚ) :
    tilt o w d = if inward w d then d/(d-(o (side w d)).slope) else 0 := by
  by_cases hd : 0<d
  · simp [tilt,side,inward,hd,not_lt.mpr hd.le]
  simp [tilt,side,inward,hd]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (l : Labels a) (c : Engine a)

def makePacket (r : Report) : Packet V :=
  let d := r.sample.slope
  let x := fastTable l c r.atParam
  let y := if inward r.window d then
    let z := fastTable l c (side r.window d)
    let v := d/(d-speedQ a z.get)
    c.cache.save ((1-v) • x.get+v • z.get)
    else x
  ⟨r.atParam,x.get,y.get⟩

theorem dual_embed (r : Report) :
    embed (makePacket l c r).dual =
    convex (tilt (quick l c) r.window r.sample.slope)
      (embed (fastTable l c r.atParam).get)
      (embed (fastTable l c (side r.window r.sample.slope)).get) := by
  rw [tilt_formula]
  unfold makePacket
  dsimp only
  split
  · rw [c.cache.law,embed_add,embed_smul,embed_smul,Rat.cast_sub,Rat.cast_one,convex]
    rfl
  simp [convex]

theorem packet_primal (r : Report) (ht : (r.atParam:ℝ) ∈ Domain) :
    let m := makePacket l c r
    ∀ i, action c (storage a m.atParam) m.primal i=netQ c a.u i :=
  (primal_iff c (makePacket l c r) ht).mpr (fast_solves l c ht)

theorem packet_value (r : Report) (ht : (r.atParam:ℝ) ∈ Domain) :
    (workQ c (makePacket l c r).atParam (makePacket l c r).primal:ℝ)=objective a r.atParam :=
  primal_value c ht (fast_solves l c ht)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.tilt_formula
#print axioms Kasumi.PressureExact.dual_embed
#print axioms Kasumi.PressureExact.packet_primal
#print axioms Kasumi.PressureExact.packet_value
