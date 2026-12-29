import ImpactTracerHeat

/-! Volume work of the two self-similar expansions. The factor arising
from the fan width cancels the singular dilation before integration.
Both physical pressures include the subtraction of the stiffening shift. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Wedge Film MeasureTheory

variable (A : Fluid) (u x t : ℝ) {a e q : ℝ}

/-- Caloric rate across the expanding part in the moving frame.
The adjacent constant states enter through their acoustic speeds. -/
def fanRate (I : Incident) (L : Load) :=
  if I.delta L < 0 then
    -I.post.c * energyDensity I.post + fanStorage I.post I.v (I.delta L) +
      Fan.cStar I.post (I.delta L) * energyDensity (I.out L)
  else 0

/-- Thermal input across a reflected wave in any of the three regimes. -/
def thermalRate (I : Incident) (L : Load) :=
  if I.delta L < 0 then fanRate I L else I.post.input (I.delta L)

theorem fan_rate_integral (I : Incident) (L : Load) (hn : I.delta L < 0) :
    fanRate I L =
      -(Fan.slope I.post * ∫ s in Fan.head I.post I.v..Fan.tail I.post I.v (I.delta L),
        Fan.P I.post I.v s - I.post.g.pInf) := by
  rw [fanRate,if_pos hn,Incident.out,dif_pos hn,
    ←Release.work_primitive_integral I.post I.v (I.range L) hn,
    ←Release.work_primitive_end I.post I.v (I.range L)]
  unfold Fan.head Fan.tail
  ring

theorem thermal_split (I : Incident) (L : Load) :
    thermalRate I L = fanRate I L + I.reflectWork L + I.reflectHeat L := by
  rw [thermalRate]
  split
  · rename_i hn
    rw [(I.no_source L hn.le).1,(I.no_source L hn.le).2,add_zero,add_zero]
  rename_i hn
  rw [fanRate,if_neg hn,zero_add,Incident.reflectWork,Incident.reflectHeat,Fluid.work,
    sub_add_cancel,Incident.rise,max_eq_right (le_of_not_gt hn)]

theorem fan_marginal (hq : -A.P < q) (hn : q < 0) (ha : t ≤ a) (he : a ≤ e)
    (B : Body) (f : ℝ → ℝ)
    (hr : ∀ z : X, t < z 0 → 0 < Fan.C A u (Fan.xi x t z) →
      reversible B z = -(Fan.P A u (Fan.xi x t z) - A.g.pInf) * (Fan.slope A / (z 0 - t))) :
    bulk a e (Release.left A u x t) (Release.right A u x t q)
      (fun z => f (z 0) * reversible B z) =
      (∫ v in a..e, f v) *
        (-(Fan.slope A * ∫ s in Fan.head A u..Fan.tail A u q, Fan.P A u s - A.g.pInf)) := by
  let c := Fan.head A u
  let h := Fan.tail A u q
  let g (s : ℝ) := Fan.P A u s - A.g.pInf
  have ho := (Fan.ordered A u hq hn).1.le
  have hw : (∫ s in c..h, g s) =
      ∫ v in (0:ℝ)..1, (h-c) * g (c+(h-c)*v) := by
    rw [intervalIntegral.integral_of_le ho,←integral_Icc_eq_integral_Ioc,fibre_integral g ho,
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
  change _ = (∫ v in a..e, f v) * (-(Fan.slope A * ∫ s in c..h, g s))
  rw [Release.left,Release.right,←Apex.weighted_eq_bulk (paths_ordered ho ha),Apex.weighted,hw,
    ←intervalIntegral.integral_const_mul,←intervalIntegral.integral_neg,←Release.product he f]
  apply integral_congr_ae
  filter_upwards [Apex.ae_reference a e] with z hz
  have ht := ha.trans_lt hz.2
  let p := Wedge.chart (path x t c) (path x t h) z
  have hx : Fan.xi x t p = Fan.raySpeed A u q z := Fan.ray_rate A u x t q ht
  have hc : 0 < Fan.C A u (Fan.xi x t p) := hx.symm ▸
    Fan.ray_bound A u hq hn z ((reference_iff z).mp hz.1).2.1.2
  change width (path x t c) (path x t h) (z 0) * (f (z 0) * reversible B p) = _
  rw [hr p ht hc,hx]
  simp only [g,c,h,width,path_pos,Fan.raySpeed,show p 0 = z 0 from rfl]
  have hd := (sub_pos.mpr ht).ne'
  field_simp
  ring

theorem cell_zero (B : Body) (h : ∀ z, reversible B z = 0)
    (ψ : Scalar) (a e : ℝ) (l r : Line) :
    (Row.cell l r B).compression a e ψ = 0 := by
  simp only [Row.compression,Row.volume,bulk,h,mul_zero,integral_zero]

theorem join_compression (P R : Row) (c q a e : ℝ) (ψ : Scalar) :
    (P.join R c q).compression a e ψ = P.compression a e ψ + R.compression a e ψ := rfl

theorem gas_compression (I : Incident) (L : Load) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (l r : Line) (ha : t ≤ a) (he : a ≤ e) (f : ℝ → ℝ) :
    (I.track L g x t l r).compression a e (fun z => f (z 0)) =
      (∫ v in a..e, f v) * fanRate I L := by
  have hb := (I.before_layer g x t hg).work
  have hc := (I.after_layer L g x t hg).work
  rw [Incident.track]
  split
  · rename_i h
    rw [cell_zero _ hb,fanRate,if_neg (not_lt.mpr h.ge),mul_zero]
  rw [Incident.packet,join_compression,join_compression,cell_zero _ hb,cell_zero _ hc,
    zero_add,add_zero,Incident.middle]
  split
  · rename_i hn
    rw [I.rear_fan L hn,Incident.tip,if_pos hn,fan_rate_integral I L hn]
    exact fan_marginal I.post I.v x t (I.range L) hn ha he _ f
      (fun _ ht hr => Fan.Shear.work I.post I.v g hg x t ht hr)
  rename_i hn
  rw [cell_zero _ hb,fanRate,if_neg hn,mul_zero]

theorem liquid_compression (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
    (hn : Release.Expanding S) (f : ℝ → ℝ) :
    (Release.cell d S b i).compression S.arrive w.finish (fun z => f (z 0)) =
      (∫ v in S.arrive..w.finish, f v) * fanRate S.water S.load := by
  rw [Release.cell,(Release.positions hn).1,(Release.positions hn).2,
    fan_rate_integral S.water S.load hn]
  refine fan_marginal S.water.post S.water.v S.depth S.arrive (S.water.range S.load)
    hn le_rfl w.late.le _ f ?_
  intro z ht _
  rw [reversible,Release.dilation d S.water.post S.water.v S.depth S.arrive b i ht]
  rfl

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.fan_rate_integral
#print axioms Kasumi.Impact.Boundary.thermal_split
#print axioms Kasumi.Impact.Boundary.fan_marginal
#print axioms Kasumi.Impact.Boundary.cell_zero
#print axioms Kasumi.Impact.Boundary.join_compression
#print axioms Kasumi.Impact.Boundary.gas_compression
#print axioms Kasumi.Impact.Boundary.liquid_compression
