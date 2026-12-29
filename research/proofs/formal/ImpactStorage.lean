import ImpactStorageGas
import ImpactStorageMatter

/-! Endpoint storage evaluated directly on the caloric sections.
The common contribution of the far left plateau cancels. The liquid
and the plate have fixed masses. The four copies share each rate. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S)

def firstStorage :=
  4 * (-w.left * energyDensity S.gas.post + w.start * gasStartRate S +
    waterMass S * internal S.liquid + steelMass w * (S.solid.e + rising d w.start))

def lastStorage :=
  4 * (-w.left * energyDensity S.gas.post + w.finish * gasEndRate S +
    waterMass S * internal S.water.post +
    (w.finish-S.arrive) * S.water.post.input (S.water.rise S.load) +
    steelMass w * (S.solid.e + rising d w.finish) +
    (w.finish-S.arrive) * (S.solid.p * S.speed))

def storage :=
  4 * (w.finish * gasEndRate S - w.start * gasStartRate S +
    S.arrive * S.liquid.input S.water.d +
    (w.finish-S.arrive) * (S.water.post.input (S.water.rise S.load) + S.solid.p * S.speed)) +
    solidTotal d w

theorem storage_join (L R : Row) (c q t : ℝ) :
    (L.join R c q).sectionAt .caloric 1 t =
      L.sectionAt .caloric 1 t + R.sectionAt .caloric 1 t := rfl

theorem storage_waiting (b i : Bool) :
    (sheet d b i (waiting w)).sectionAt .caloric 1 w.start =
      firstStorage d w / 4 := by
  rw [waiting,sheet,storage_join,sheet,gas_start_storage,sheet,storage_join,
    support_storage,firstStorage,sheet,Row.sectionAt,Row.volume,still_pos,still_pos,slice_wet]
  unfold waterMass
  ring

theorem storage_coupled (h : S.Oriented) (hn : Nonexpanding S) (b i : Bool) :
    (sheet d b i (coupled w)).sectionAt .caloric 1 w.finish =
      lastStorage d w / 4 := by
  rw [coupled,sheet,storage_join,moving_storage d b i w h,sheet,storage_join,
    return_storage d b i S hn,sheet,gas_end_storage,lastStorage]
  ring

theorem storage_first : (ledger d w).first = firstStorage d w := by
  simp only [ledger,sectionAt,four,both,ones,storage_waiting]
  ring

theorem storage_last (h : S.Oriented) (hn : Nonexpanding S) :
    (ledger d w).last = lastStorage d w := by
  simp only [ledger,sectionAt,four,both,ones,storage_coupled d w h hn]
  ring

theorem storage_change (h : S.Oriented) (hn : Nonexpanding S) :
    (ledger d w).last - (ledger d w).first = storage d w := by
  rw [storage_last d w h hn,storage_first,lastStorage,firstStorage,front_storage,
    storage,solidTotal,elapsed,rising,rising]
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.storage_join
#print axioms Kasumi.Impact.Film.storage_waiting
#print axioms Kasumi.Impact.Film.storage_coupled
#print axioms Kasumi.Impact.Film.storage_first
#print axioms Kasumi.Impact.Film.storage_last
#print axioms Kasumi.Impact.Film.storage_change
