import WallLedgerProjection

/-! Two graph corrections certify a stored velocity without demanding
that the GPU pressure or the stored velocity solve any equation. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

def Cert (w : Vec E) (p : Vec V) (h : Vec E) := B g h = B g (corrected g w p)
def polar {I : Type*} (u v : Vec I) := v+v-u
def kinetic (u v : Vec E) := sqN (R g) v - sqN (R g) (P g u)
def distanceSq (u v : Vec E) := sqN (R g) (v - P g u)
def pressureSq (u : Vec E) (p : Vec V) := sqN (R g) (corrected g u p - P g u)
def drift (u v : Vec E) (p : Vec V) := sqN (R g) v - sqN (R g) (corrected g u p)
def offset (u v : Vec E) (p q : Vec V) :=
  sqN (R g) v - bil (R g) (corrected g u p) (corrected g (polar u v) q)
def lost (h k : Vec E) := bil (R g) (Q g h) (Q g k)

variable {u v h k : Vec E} {p q : Vec V}

theorem corrected_proj (u : Vec E) (p : Vec V) : P g (corrected g u p) = P g u := by
  rw [corrected,map_sub,proj_gradient,sub_zero]

theorem corrected_normal (hc : Cert g u p h) :
    Q g (corrected g u p) = Q g h := by
  have hf : B g (corrected g u p-h) = 0 := by rw [map_sub,←hc,sub_self]
  have ht := fixes g hf
  rw [map_sub] at ht
  change corrected g u p-P g (corrected g u p) = h-P g h
  apply sub_eq_zero.mp
  rw [show corrected g u p-P g (corrected g u p) - (h-P g h) = (corrected g u p-h) - (P g (corrected g u p)-P g h) by abel,ht,sub_self]

theorem exact_cross (hu : Cert g u p h) (hv : Cert g v q k) :
    bil (R g) (P g u) (P g v) =
      bil (R g) (corrected g u p) (corrected g v q) - lost g h k := by
  rw [splits g (corrected g u p),corrected_proj,corrected_proj,corrected_normal g hu,
    corrected_normal g hv,lost,add_sub_cancel_right]

theorem energy_measure (hu : Cert g u p h) :
    sqN (R g) (P g u) = sqN (R g) (corrected g u p)-lost g h h :=
  exact_cross g hu hu

theorem kinetic_read (hu : Cert g u p h) (v : Vec E) :
    kinetic g u v = drift g u v p + lost g h h := by
  rw [kinetic,drift,energy_measure g hu]
  ring

theorem pressure_read (hu : Cert g u p h) (a : Vec V) :
    pressureSq g u a =
      sqN (R g) (corrected g u a) - sqN (R g) (corrected g u p) + lost g h h := by
  have hz : corrected g u a - P g u = Q g (corrected g u a) := by
    change _ = corrected g u a - P g (corrected g u a)
    rw [corrected_proj]
  have he := orthogonal g (corrected g u a)
  rw [corrected_proj,energy_measure g hu] at he
  rw [pressureSq,hz]
  linarith only [he]

theorem split_storage (u v : Vec E) (a : Vec V) :
    kinetic g u v = drift g u v a + pressureSq g u a := by
  have hc : Cert g u a (corrected g u a) := rfl
  rw [kinetic_read g hc,pressure_read g hc,sub_self,zero_add]

theorem polar_identity (u v : Vec E) :
    distanceSq g u v = sqN (R g) v - bil (R g) (P g u) (P g (polar u v)) := by
  have h : bil (R g) v (P g u) = bil (R g) (P g u) (P g v) := by
    calc
      _ = bil (R g) (P g v + Q g v) (P g u) := by rw [recover]
      _ = _ := by
        rw [map_add,LinearMap.add_apply,normal g (solenoidal g u),add_zero,commute]
  rw [distanceSq,sq_sub,h,polar,map_sub,map_add]
  simp only [map_add,map_sub,sqN]
  ring

theorem distance_read (hu : Cert g u p h) (hz : Cert g (polar u v) q k) :
    distanceSq g u v = offset g u v p q + lost g h k := by
  rw [polar_identity,exact_cross g hu hz,offset]
  ring

omit [Fintype V] in
theorem two_residuals (hu : Cert g u p h) (hv : Cert g v q k) :
    Cert g (polar u v) (polar p q) (polar h k) := by
  simp only [Cert,polar,corrected,map_add,map_sub] at hu hv ⊢
  rw [hu,hv]
  abel

omit [Fintype V] in
theorem one_residual (hu : Cert g u p h) (v : Vec E) :
    Cert g (polar u v) (-p) (v + v - (corrected g u p + corrected g u p) + h) := by
  simp only [Cert,polar,corrected,map_neg,map_add,map_sub] at hu ⊢
  rw [hu]
  abel

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.corrected_proj
#print axioms Kasumi.WallLedger.corrected_normal
#print axioms Kasumi.WallLedger.exact_cross
#print axioms Kasumi.WallLedger.energy_measure
#print axioms Kasumi.WallLedger.kinetic_read
#print axioms Kasumi.WallLedger.pressure_read
#print axioms Kasumi.WallLedger.split_storage
#print axioms Kasumi.WallLedger.polar_identity
#print axioms Kasumi.WallLedger.distance_read
#print axioms Kasumi.WallLedger.two_residuals
#print axioms Kasumi.WallLedger.one_residual
