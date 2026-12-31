import ImpactBands

/-! Secondary pressure readings. No lower bound on the second
impedance ratio is needed. The gain depends on the known load. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

def relay (o : Shot) (R : Fluid) (L : Load) (a : Fluid) := read o a R L
def relayGain (o : Shot) (R : Fluid) (L : Load) :=
  softGain o R.load / transferFactor R L o.d o.rise.le

variable {o : Shot} {R a b : Fluid} {L : Load}

theorem relay_order (L : Load) :
    relay o R L a < relay o R L b ↔ signal o R.load a < signal o R.load b := by
  have go (a b : Fluid) (h : signal o R.load a < signal o R.load b) :
      relay o R L a < relay o R L b :=
    transfer_strict (i := (incident o a).transmit R) (j := (incident o b).transmit R) L rfl h
  refine ⟨fun he => lt_of_not_ge (fun h => ?_),go a b⟩
  rcases h.eq_or_lt with hx|hx
  · exact he.ne ((read_iff o a b R L).mpr hx.symm)
  exact he.asymm (go b a hx)

theorem relay_le (L : Load) :
    relay o R L a ≤ relay o R L b ↔ signal o R.load a ≤ signal o R.load b :=
  le_iff_le_iff_lt_iff_lt.mpr (relay_order L)

theorem relay_valley (hs : R.load.Z o.d < o.Z) (L : Load) :
    Valley o (relay o R L) (relayGain o R L) := by
  have v := signal_valley hs
  have hp := transferFactor_pos R L o.rise.le
  refine ⟨div_pos v.pos hp,?_,?_⟩
  · intro a b c ha hb hc hab hbc
    simp only [lt_max_iff,relay_order]
    exact lt_max_iff.mp (v.shape a b c ha hb hc hab hbc)
  intro a c ha hc h
  have hg : foot o (signal o R.load) a c := fun b hb hi => (relay_le L).mp (h b hb hi)
  have he := v.growth _ _ ha hc hg
  have hx := hg c hc right_mem_uIcc
  have hk := transfer_ordered (i := (incident o a).transmit R) (j := (incident o c).transmit R)
    L rfl hx (soft_rise hc hs).le
  rw [relayGain,div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm (_ - _ : ℝ)]
  exact he.trans hk

theorem relay_two_intervals (hs : R.load.Z o.d < o.Z) (L : Load) (u e : ℝ) :
    let p := relay o R L
    let v := spectralWidth (relayGain o R L) e
    candidates o p u e = band o p u e false ∪ band o p u e true ∧
      ∀ inc, OrdConnected (band o p u e inc) ∧
        ∀ x ∈ band o p u e inc, ∀ y ∈ band o p u e inc,
          |y-x| ≤ v ∧ |o.loss y-o.loss x| ≤ o.breadth v := by
  have k := relay_valley hs L
  exact ⟨partition k u e,fun inc => ⟨interval k u e inc,fun _ hx _ hy => band_width k hx hy⟩⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.relay_order
#print axioms Kasumi.Impact.Echo.relay_le
#print axioms Kasumi.Impact.Echo.relay_valley
#print axioms Kasumi.Impact.Echo.relay_two_intervals
