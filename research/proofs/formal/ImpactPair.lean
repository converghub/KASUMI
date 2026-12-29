import ImpactRibbon

/-! Per-constituent weak balances are retained. Pairing both streams
cancels the transverse resistance force and the total energy exchange.
Their nonzero thermal sources survive. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

def net (a e : ℝ) (j : Channel) (φ : Scalar) (R : Row) :=
  R.sectionAt j φ e - R.sectionAt j φ a + R.outward a e j φ - R.weak a e j φ

def distributed (a e : ℝ) (T : Ribbon) (f : Scalar) :=
  water (fun l r => bulk a e l r f) T
def structural (a e : ℝ) (T : Ribbon) (f : Scalar) :=
  steel (fun l r => bulk a e l r f) T

def dissipation (d : Setup) (a e : ℝ) (φ : Scalar) (T : Ribbon) :=
  distributed a e T (fun z => φ z * drift d (z 0)^2) +
    distributed a e T φ * fluidRate d + structural a e T φ * solidRate d

def waves (a e : ℝ) (φ : Scalar) (R : Row) :=
  R.reversible a e φ + R.heat a e φ

variable {d : Setup} {a e : ℝ} {T : Ribbon} {φ : Scalar} {l r : Line} {B : Body}

theorem ends (h : Valid d a e T) (b i : Bool) :
    RegularFlux (sheet d b i T).first ∧ RegularFlux (sheet d b i T).last := by
  induction T with
  | gas R => exact h.2.2
  | liquid l r A u => exact ⟨wet_smooth d A u b i,wet_smooth d A u b i⟩
  | solid l r A v => exact ⟨plate_smooth d A v b,plate_smooth d A v b⟩
  | join L R c q hL hR =>
    rw [Valid] at h
    exact ⟨(hL h.1).1,(hR h.2.1).2⟩

theorem regular_chart (hr : RegularFlux B) (j : Channel) :
    Apex.Regular a e l r (j.flow B) (fun k => j.flow B k ∘ chart l r) :=
  ⟨fun i _ _ => ((hr j i).comp (Apex.chart_smooth l r)).contDiffAt,
    fun _ _ _ => rfl,fun i _ _ _ => (hr j i).differentiable le_rfl _,Or.inr (fun _ _ _ => rfl)⟩

theorem weak_cell (ha : a < e) (ho : Ordered a e l r) (hr : RegularFlux B)
    (j : Channel) (hp : ContDiff ℝ 1 φ) :
    net a e j φ (.cell l r B) =
      bulk a e l r (fun z => φ z * divergence (j.flow B) z) := by
  have p := Apex.weak_source ha ho (regular_chart hr j)
    (f := divergence (j.flow B)) (fun _ _ _ => rfl) hp
  simp only [net,Row.sectionAt,Row.volume,Row.outward,Row.right,Row.left,Row.last,
    Row.first,Row.east,Row.west,Row.side,Row.weak]
  linear_combination -p

theorem pair_cell (ha : a < e) (ho : Ordered a e l r) {L R : Body}
    (hl : RegularFlux L) (hr : RegularFlux R) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    net a e j φ (.cell l r L) + net a e j φ (.cell l r R) =
      bulk a e l r (fun z => φ z * (divergence (j.flow L) z + divergence (j.flow R) z)) := by
  rw [weak_cell ha ho hl j hp,weak_cell ha ho hr j hp]
  unfold bulk
  rw [←integral_add ((hp.continuous.mul (divergence_cont (hl j))).continuousOn.integrableOn_compact
    (region_compact ho)) ((hp.continuous.mul (divergence_cont (hr j))).continuousOn.integrableOn_compact
    (region_compact ho))]
  simp only [mul_add]

theorem wet_pair (d : Setup) (A : Fluid) (u : ℝ) (b : Bool) (j : Channel) (z : X) :
    divergence (j.flow (wet d A u b false)) z + divergence (j.flow (wet d A u b true)) z =
    j.weight * (2*A.ρ*(fluidRate d + drift d (z 0)^2)) := by
  have h := cancellation (bath_system d A u b z)
  cases j with
  | density => simp [Channel.flow,Channel.weight,wet_continuity]
  | impulse i =>
    simpa only [Channel.flow,Channel.weight,zero_mul,Fintype.sum_bool,add_comm] using h.1 i
  | energy =>
    simpa only [Channel.flow,Channel.weight,zero_mul,Fintype.sum_bool,add_comm] using h.2
  | caloric => simp only [Channel.flow,Channel.weight,wet_heat]; ring

theorem plate_rate (d : Setup) (A : Solid.Material) {v : ℝ} (hv : v < A.c)
    (b : Bool) (j : Channel) (z : X) :
    divergence (j.flow (plate d A v b)) z =
    j.weight * ((A.ρ / Solid.stretchRatio A v) * solidRate d) := by
  have h := plate_equations d A hv b z
  cases j with
  | density => simp [Channel.flow,Channel.weight,h.continuity]
  | impulse i => simp [Channel.flow,Channel.weight,h.impulse]
  | energy => simp [Channel.flow,Channel.weight,h.energy]
  | caloric => simp [Channel.flow,Channel.weight,(exact_rate h).1,plate_loss,plate_work]

def surplus (a e : ℝ) (j : Channel) (φ : Scalar) (R : Row) :=
  net a e j φ R - j.weight * waves a e φ R

theorem through_face {L R : Row} {c q : ℝ}
    (hl : RegularFlux L.last) (hr : RegularFlux R.first) (he : L.east = R.west)
    (hf : OnFace a L.east L.last R.first c q) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    R.left a e j φ - L.right a e j φ =
      j.weight * (span a e L.east φ * (c+q)) := by
  rw [Row.left,Row.right,←he]
  unfold face span
  rw [←integral_sub (trace_integrable a e L.east (test_contDiff (hr j) hp))
    (trace_integrable a e L.east (test_contDiff (hl j) hp)),←integral_mul_const,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Apex.ae_footprint a e] with y hy
  rw [through_test,through_test,←mul_sub,(hf _ hy rfl).jump_rate]
  ring

theorem surplus_join {L R : Ribbon} {c q : ℝ} (h : Valid d a e (L.join R c q))
    (b i : Bool) (j : Channel) (hp : ContDiff ℝ 1 φ) :
    surplus a e j φ (sheet d b i (L.join R c q)) =
      surplus a e j φ (sheet d b i L) + surplus a e j φ (sheet d b i R) := by
  rw [Valid] at h
  obtain ⟨l,r,k⟩ := h
  have m := through_face (e := e) (ends l b i).2 (ends r b i).1
    (k b i).1 (k b i).2 j hp
  simp only [surplus,sheet,net,waves,Row.outward,Row.sectionAt,Row.reversible,
    Row.compression,Row.heat,Row.volume,Row.surfaces,Row.east,Row.west,Row.first,Row.last,
    Row.right,Row.left,Row.weak,Row.side] at m ⊢
  linear_combination m

theorem zero_waves (a e : ℝ) (l r : Line) (φ : Scalar) (hw : ∀ z, reversible B z = 0) :
    waves a e φ (.cell l r B) = 0 := by
  simp [waves,Row.reversible,Row.heat,Row.surfaces,Row.compression,Row.volume,bulk,hw]

theorem wet_integral (d : Setup) (A : Fluid) (j : Channel) (ho : Ordered a e l r)
    (hp : ContDiff ℝ 1 φ) :
    bulk a e l r (fun z => φ z * (j.weight * (2*A.ρ*(fluidRate d + drift d (z 0)^2)))) =
      2*j.weight * (A.ρ * bulk a e l r (fun z => φ z * drift d (z 0)^2) +
        A.ρ * bulk a e l r φ * fluidRate d) := by
  have hc : Continuous (fun z : X => φ z * drift d (z 0)^2) :=
    hp.continuous.mul ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.sub (continuous_apply (0 : Slot))))).pow 2)
  have h₁ := hc.continuousOn.integrableOn_compact (μ := volume) (region_compact ho)
  have h₂ := hp.continuous.continuousOn.integrableOn_compact (μ := volume) (region_compact ho)
  unfold bulk
  rw [mul_assoc A.ρ,←mul_add,←integral_mul_const,←integral_add h₁ (h₂.mul_const _),
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem plate_integral (d : Setup) (v : ℝ) (A : Solid.Material) (j : Channel)
    (a e : ℝ) (l r : Line) (φ : Scalar) :
    bulk a e l r (fun z => φ z * (j.weight * ((A.ρ / Solid.stretchRatio A v) * solidRate d))) =
      j.weight * ((A.ρ / Solid.stretchRatio A v) * bulk a e l r φ * solidRate d) := by
  unfold bulk
  rw [integral_mul_const]
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.ends
#print axioms Kasumi.Impact.Film.regular_chart
#print axioms Kasumi.Impact.Film.weak_cell
#print axioms Kasumi.Impact.Film.pair_cell
#print axioms Kasumi.Impact.Film.wet_pair
#print axioms Kasumi.Impact.Film.plate_rate
#print axioms Kasumi.Impact.Film.through_face
#print axioms Kasumi.Impact.Film.surplus_join
#print axioms Kasumi.Impact.Film.zero_waves
#print axioms Kasumi.Impact.Film.wet_integral
#print axioms Kasumi.Impact.Film.plate_integral
