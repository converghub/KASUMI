import ImpactReleaseSource
import ImpactReleaseJoint

/-! Pairwise exchange and exterior balance in the rarefied layer. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable (d : Setup) (a : Fluid) (u x t : ℝ) {e q : ℝ} (b i : Bool) {ψ : Scalar} (j : Channel)

def panel (q : ℝ) :=
  Row.cell (left a u x t) (right a u x t q) (branch d a u x t b i)

theorem weak_stream (hq : -a.P < q) (hn : q < 0) (he : t < e) (hp : ContDiff ℝ 1 ψ) :
    net t e j ψ (panel d a u x t b i q) =
      bulk t e (left a u x t) (right a u x t q)
        (fun z => ψ z * divergence (j.flow (branch d a u x t b i)) z) := by
  have p := Apex.weak_source he (widening a u x t hq hn) (regular d a u x t b i hq hn j)
    (f := divergence (j.flow (branch d a u x t b i))) (fun _ _ _ => rfl) hp
  simp only [panel,net,Row.sectionAt,Row.volume,Row.outward,Row.right,Row.left,Row.last,
    Row.first,Row.east,Row.west,Row.side,Row.weak]
  linear_combination -p

theorem pair_net (hq : -a.P < q) (hn : q < 0) (he : t < e) (hp : ContDiff ℝ 1 ψ) :
    net t e j ψ (panel d a u x t b false q) + net t e j ψ (panel d a u x t b true q) =
      j.weight * ((panel d a u x t b false q).reversible t e ψ +
        (panel d a u x t b true q).reversible t e ψ + 2 * fanDrag d a u x t e q ψ) := by
  have ho := widening a u x t (e := e) hq hn
  have hd (i : Bool) := (regular d a u x t b i hq hn j).source_integrable ho hp
  have hr (i : Bool) := work_integrable d a u x t b i hq hn hp e
  have hw := drag_integrable d a u x t hq hn hp.continuous e
  rw [weak_stream d a u x t b false j hq hn he hp,weak_stream d a u x t b true j hq hn he hp]
  simp only [panel,Row.reversible,Row.compression,Row.surfaces,Row.volume,add_zero,fanDrag,bulk]
  rw [←integral_add (hd false) (hd true),←integral_add' (hr false) (hr true),
    ←integral_const_mul,←integral_add ((hr false).add (hr true)) (hw.const_mul _),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Apex.ae_region ho] with z hz
  simp only [Pi.add_apply]
  rw [←mul_add,pair_rate d a u x t b j hz.2 (sound a u x t hq hz.1 hz.2)]
  ring

variable {S : Stack} (w : Window S)

def middleDrag (φ : Bool → Scalar) := 2 * both fun b =>
  fanDrag d S.water.post S.water.v S.depth S.arrive w.finish (S.water.delta S.load) (φ b)

theorem cell_net (hn : Expanding S) (hp : ContDiff ℝ 1 ψ) :
    net S.arrive w.finish j ψ (cell d S b false) + net S.arrive w.finish j ψ (cell d S b true) =
      j.weight * ((cell d S b false).reversible S.arrive w.finish ψ +
        (cell d S b true).reversible S.arrive w.finish ψ +
        2 * fanDrag d S.water.post S.water.v S.depth S.arrive w.finish (S.water.delta S.load) ψ) := by
  unfold cell
  rw [(positions hn).1,(positions hn).2]
  exact pair_net d _ _ _ _ b j (S.water.range _) hn w.late hp

theorem cell_balance (φ : Bool → Scalar) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    (four fun b i => (cell d S b i).weak S.arrive w.finish j (φ b)) + j.weight *
      ((four fun b i => (cell d S b i).reversible S.arrive w.finish (φ b)) + middleDrag d w φ) =
    (four fun b i => (cell d S b i).sectionAt j (φ b) w.finish) -
    (four fun b i => (cell d S b i).sectionAt j (φ b) S.arrive) +
    (four fun b i => exterior S.arrive w.finish j (φ b) b (cell d S b i)) := by
  have l := cell_net d false j w hn (hp false)
  have r := cell_net d true j w hn (hp true)
  have h (i : Bool) : inner S.arrive w.finish j (φ false) false (cell d S false i) =
      inner S.arrive w.finish j (φ true) true (cell d S true i) :=
    lip_side_eq _ _ hc (transverse d S.water.post S.water.v S.depth S.arrive i j)
  simp only [net,split_outward S.arrive w.finish j (φ false) false,
    split_outward S.arrive w.finish j (φ true) true,sign,if_true,Bool.false_eq_true,if_false] at l r
  simp only [four,both,middleDrag]
  linear_combination -l - r + h false + h true

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.weak_stream
#print axioms Kasumi.Impact.Film.Release.pair_net
#print axioms Kasumi.Impact.Film.Release.cell_net
#print axioms Kasumi.Impact.Film.Release.cell_balance
