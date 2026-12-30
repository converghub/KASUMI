import ImpactActualHeat

/-! Constituent balances before cancellation. Each stream has its own
test function. The momentum source has sign opposite to resistance and
the total energy source is the symmetric exchange specified by System. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def streamSource (j : Channel) (i : Bool) (m : Mixture Bool) (z : X) : ℝ :=
  match j with
  | .density => 0
  | .impulse l => -resistance m z i l
  | .energy => energySource m z i
  | .caloric => reversible (m.phase i) z + viscosity (m.phase i) z + energySource m z i +
      ∑ l, resistance m z i l * (m.phase i).v z l

def rowSource (j : Channel) (ψ : Scalar) (B : Body) : Scalar :=
  fun z => ψ z * divergence (j.flow B) z

def frontSource (a e : ℝ) (ψ : Scalar) (R : Row) :=
  R.surfaces (fun l c _ => span a e l ψ*c) + R.heat a e ψ

variable (j : Channel) {ψ : Scalar} {a e : ℝ} {R : Row} {T : Ribbon} {d : Setup}

theorem stream_div {m : Mixture Bool} {z : X} (i : Bool) (h : System m z) :
    divergence (j.flow (m.phase i)) z = streamSource j i m z := by
  cases j with
  | density => exact (h.eqs i).continuity
  | impulse l => exact (h.eqs i).impulse l
  | energy => exact (h.eqs i).energy
  | caloric => exact (exact_rate (h.eqs i)).1

theorem source_gas (hp : ContDiff ℝ 1 ψ) : LocalIntegral (rowSource j ψ) := by
  intro a e l r B h
  obtain ⟨F,hF⟩ := h.regular j
  exact hF.source_integrable h.ordered hp

theorem source_smooth (hp : ContDiff ℝ 1 ψ) : SmoothIntegral (rowSource j ψ) := by
  intro a e l r B ho h _
  exact (regular_chart h j).source_integrable ho hp

theorem gas_rate (h : R.valid a e) :
    R.addUp (rowSource j ψ) a e = j.weight * R.compression a e ψ := by
  induction R with
  | cell l r B =>
    change Panel a e l r B at h
    simp only [Row.addUp,Row.volume,rowSource,Row.compression,bulk,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Apex.ae_region h.ordered] with z hz
    rw [(h.in_region z hz.1 hz.2).div]
    ring
  | join L R c q hl hr =>
    rw [Row.valid] at h
    change L.addUp _ a e + R.addUp _ a e =
      j.weight * (L.compression a e ψ + R.compression a e ψ)
    rw [hl h.1,hr h.2.1,mul_add]

theorem surplus_rate (ha : a < e) (h : Valid d a e T) (b i : Bool)
    (hp : ContDiff ℝ 1 ψ) :
    let R := sheet d b i T
    surplus a e j ψ R = R.addUp (rowSource j ψ) a e - j.weight * R.compression a e ψ := by
  dsimp only
  induction T with
  | gas R =>
    change surplus _ _ _ _ R = _
    rw [show sheet d b i (.gas R) = R from rfl,gas_rate j h.1,sub_self]
    have k := Row.balance ha h.1 j hp
    unfold surplus net waves
    linarith only [k]
  | liquid l r A u =>
    change Ordered a e l r at h
    rw [sheet,surplus,weak_cell ha h (wet_smooth d A u b i) j hp]
    simp [waves,Row.reversible,Row.heat,Row.surfaces,Row.addUp,Row.volume,rowSource,
      Row.compression,wet_work,bulk]
  | solid l r A v =>
    rw [Valid] at h
    rw [sheet,surplus,weak_cell ha h.1 (plate_smooth d A v b) j hp]
    simp [waves,Row.reversible,Row.heat,Row.surfaces,Row.addUp,Row.volume,rowSource,
      Row.compression,plate_work,bulk]
  | join L R c q hl hr =>
    have k := surplus_join h b i j hp
    rw [Valid] at h
    rw [k,hl h.1,hr h.2.1]
    simp only [sheet,Row.addUp,Row.compression,Row.volume]
    ring

theorem stream_net (ha : a < e) (h : Valid d a e T) (b i : Bool)
    (hp : ContDiff ℝ 1 ψ) :
    let R := sheet d b i T
    net a e j ψ R = R.addUp (rowSource j ψ) a e + j.weight * frontSource a e ψ R := by
  have k := surplus_rate j ha h b i hp
  simp only [surplus,waves,Row.reversible,frontSource] at k ⊢
  linarith only [k]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.stream_div
#print axioms Kasumi.Impact.Solution.source_gas
#print axioms Kasumi.Impact.Solution.source_smooth
#print axioms Kasumi.Impact.Solution.gas_rate
#print axioms Kasumi.Impact.Solution.surplus_rate
#print axioms Kasumi.Impact.Solution.stream_net
