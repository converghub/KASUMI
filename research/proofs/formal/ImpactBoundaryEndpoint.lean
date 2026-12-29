import ImpactBoundaryStorage
import ImpactCoarseLedger

/-! Direct integration of the two snapshots in slab lengths.
The solid reference value is an argument. Changing it shifts both
readings by the same constant, so the difference needs no calibration. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film

variable (d : Setup) {S : Stack} (w : Window S)

def tailTime := w.finish - S.arrive
def riseTotal := elapsed w * d.coeff * d.rate^2
def baseline := S.solid.e + rising d w.start

def initialSlabs (U : ℝ) :=
  4 * ((S.gas.s * w.start - w.left) * energyDensity S.gas.post -
    S.gas.s * w.start * energyDensity S.gas.a + S.depth * energyDensity S.liquid +
    steelMass w * U)

def gasSlabs :=
  (S.gas.rear S.liquid.load * w.finish - w.left) * energyDensity S.gas.post +
    fanPart S.gas S.liquid.load * w.finish +
    (S.water.v - S.gas.tip S.liquid.load) * w.finish * energyDensity (S.gas.out S.liquid.load)

def liquidSlabs :=
  (S.depth + S.water.rear S.load * tailTime w - S.water.v * w.finish) *
    energyDensity S.water.post + fanPart S.water S.load * tailTime w +
    (S.speed - S.water.tip S.load) * tailTime w * energyDensity (S.water.out S.load)

def plateSlabs (U : ℝ) :=
  let J := Solid.stretchRatio S.solid S.speed
  (w.right - S.depth - S.solid.c * tailTime w) * S.solid.ρ * (U + riseTotal d w) +
    (S.solid.c - S.speed) * tailTime w *
      (S.solid.ρ * (U + riseTotal d w) + S.liquid.p * (1-J)) / J

def finalSlabs (U : ℝ) := 4 * (gasSlabs w + liquidSlabs w + plateSlabs d w U)

theorem gas_slabs :
    gasSlabs w = -w.left * energyDensity S.gas.post + w.finish * gasEndRate S := by
  rw [gasSlabs,gasEndRate]
  ring

theorem liquid_slabs :
    liquidSlabs w = waterMass S * internal S.water.post +
      tailTime w * thermalRate S.water S.load := by
  rw [liquidSlabs,←reflected_rate,←at_arrival S,Stack.speed,energyDensity,tailTime]
  ring

theorem plate_slabs (h : S.Oriented) (U : ℝ) :
    plateSlabs d w U = steelMass w * (U + riseTotal d w) +
      tailTime w * (S.solid.p * S.speed) := by
  let J := Solid.stretchRatio S.solid S.speed
  have hj : 0 < J := Solid.ratio_pos S.solid h
  have hv : S.solid.c - S.speed = S.solid.c * J := by
    rw [show J = 1 - S.speed / S.solid.c from rfl,mul_sub,mul_one,
      mul_div_cancel₀ _ S.solid.speed.ne']
  rw [plateSlabs,S.solid_base,hv,steelMass]
  simp only [←show J = Solid.stretchRatio S.solid S.speed from rfl]
  rw [mul_assoc S.solid.c J, mul_assoc S.solid.c, mul_assoc J,
    mul_left_comm S.solid.c J, mul_div_cancel_left₀ _ hj.ne']
  linear_combination (tailTime w * S.solid.p) * hv

theorem initial_slabs :
    (Solution.ledger d w).first = initialSlabs w (baseline d w) := by
  have he : (Solution.ledger d w).first = (Film.ledger d w).first := by
    rw [Solution.ledger]
    split <;> rfl
  rw [he,storage_first,firstStorage,initialSlabs,baseline,gasStartRate,waterMass,
    show energyDensity S.liquid = S.liquid.ρ * internal S.liquid from rfl]
  ring

theorem terminal_storage (h : S.Oriented) :
    (Solution.ledger d w).last =
      4 * (-w.left * energyDensity S.gas.post + w.finish * gasEndRate S +
        waterMass S * internal S.water.post + (w.finish-S.arrive) * thermalRate S.water S.load +
        steelMass w * (S.solid.e + rising d w.finish) +
        (w.finish-S.arrive) * (S.solid.p * S.speed)) := by
  rw [Solution.ledger]
  split
  · rename_i hn
    rw [←liquid_release S hn]
    simp only [Release.ledger,Release.terminal,four,both,ones,Release.storage_after d w h hn,
      Release.finalStorage]
    ring
  rename_i hn
  rw [storage_last d w h (le_of_not_gt hn),lastStorage,thermalRate,if_neg hn,Incident.rise,
    max_eq_right (le_of_not_gt hn)]

theorem final_slabs (h : S.Oriented) :
    (Solution.ledger d w).last = finalSlabs d w (baseline d w) := by
  have hr : baseline d w + riseTotal d w = S.solid.e + rising d w.finish := by
    simp only [baseline,riseTotal,elapsed,rising,solidRate]
    ring
  rw [terminal_storage d w h,finalSlabs,plate_slabs d w h,hr,liquid_slabs,gas_slabs,tailTime]
  ring

theorem slab_change (h : S.Oriented) (U : ℝ) :
    finalSlabs d w U - initialSlabs w U = storageTotal d w := by
  rw [finalSlabs,gas_slabs,liquid_slabs,plate_slabs d w h,initialSlabs,front_storage,
    storageTotal,gasStartRate,tailTime,riseTotal,solidTotal,solidRate,waterMass,
    show energyDensity S.liquid = S.liquid.ρ * internal S.liquid from rfl]
  ring

theorem slab_offsets (h : S.Oriented) (U : ℝ) :
    let offset := 4 * steelMass w * (baseline d w-U)
    Coarse.stored d w w.start - initialSlabs w U = offset ∧
    Coarse.stored d w w.finish - finalSlabs d w U = offset := by
  rw [Coarse.start_storage d w h,Coarse.finish_storage d w h,initial_slabs,final_slabs d w h]
  simp only [initialSlabs,finalSlabs,plate_slabs d w h]
  constructor <;> ring

theorem calibrated (ht : d.start = w.start) (he : S.solid.e = 1) : baseline d w = 1 := by
  simp [baseline,he,rising,ht]

theorem absolute_endpoints (h : S.Oriented) (hb : baseline d w = 1) :
    Coarse.stored d w w.start = initialSlabs w 1 ∧
    Coarse.stored d w w.finish = finalSlabs d w 1 := by
  rw [Coarse.start_storage d w h,Coarse.finish_storage d w h,initial_slabs,final_slabs d w h,hb]
  exact ⟨rfl,rfl⟩

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.gas_slabs
#print axioms Kasumi.Impact.Boundary.liquid_slabs
#print axioms Kasumi.Impact.Boundary.plate_slabs
#print axioms Kasumi.Impact.Boundary.initial_slabs
#print axioms Kasumi.Impact.Boundary.terminal_storage
#print axioms Kasumi.Impact.Boundary.final_slabs
#print axioms Kasumi.Impact.Boundary.slab_change
#print axioms Kasumi.Impact.Boundary.slab_offsets
#print axioms Kasumi.Impact.Boundary.calibrated
#print axioms Kasumi.Impact.Boundary.absolute_endpoints
