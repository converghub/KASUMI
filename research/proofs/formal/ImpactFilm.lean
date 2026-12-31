import ImpactSection
import ImpactLong

/-! A mechanically coupled run. Both gas reflections are allowed,
including a sheared expansion fan. The liquid can have a returning
compression or an exact impedance match. The liquid uses the two
transverse profiles supplied by the film, replacing Stack.g. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable {S : Stack} (w : Window S)

def Nonexpanding (S : Stack) := 0 ≤ S.water.delta S.load
def aligned (S : Stack) := path S.depth S.arrive S.speed

def initialGas : Row :=
  let u := path 0 0 S.gas.s
  (Row.cell (still w.left) u S.incident).join (.cell u (still 0) S.air)
    (S.gas.a.work S.gas.d) (S.gas.a.heat S.gas.d)

def support : Ribbon := .solid (still S.depth) (still w.right) S.solid 0

def waiting : Ribbon :=
  let j := (Ribbon.liquid (still 0) (still S.depth) S.liquid 0).join (support w) 0 0
  (Ribbon.gas (initialGas w)).join j 0 0

def travel (S : Stack) : Ribbon :=
  let u := path 0 0 S.water.s
  (Ribbon.liquid (path 0 0 S.water.v) u S.water.post S.water.v).join
    (.liquid u (still S.depth) S.liquid 0)
    (S.liquid.work S.water.d) (S.liquid.heat S.water.d)

def crossing : Ribbon := ((Ribbon.gas w.gas).join (travel S) 0 0).join (support w) 0 0

def reverseLine (S : Stack) := path S.depth S.arrive (S.water.rear S.load)

def returnFlow (S : Stack) : Ribbon :=
  let l := path 0 0 S.water.v
  if S.water.delta S.load = 0 then .liquid l (aligned S) S.water.post S.water.v else
    (Ribbon.liquid l (reverseLine S) S.water.post S.water.v).join
      (.liquid (reverseLine S) (aligned S) (S.water.out S.load) S.speed)
      (S.water.reflectWork S.load) (S.water.reflectHeat S.load)

def moving : Ribbon :=
  let u := path S.depth S.arrive S.solid.c
  (Ribbon.solid (aligned S) u S.solid S.speed).join (.solid u (still w.right) S.solid 0)
    (S.solid.p*S.speed) 0

def coupled : Ribbon := ((Ribbon.gas w.gas).join (returnFlow S) 0 0).join (moving w) 0 0

variable (d : Setup) (S : Stack) (b i : Bool)

theorem air_joint (z : X) :
    Transfer S.air (wet d S.liquid 0 b i) 0 0 0 z ∧
      Seam.Joint S.air (wet d S.liquid 0 b i) z axis 0 0 0 0 := by
  have h := profile_layer (S.gas.incoming_layer S.f 0 0 S.smooth_f)
  rw [S.fluid_base] at h
  exact normal_contact h (wet_profile d S.liquid 0 b i) S.gas.a.density S.liquid.density z

theorem rest_joint (z : X) :
    Transfer (wet d S.liquid 0 b i) (plate d S.solid 0 b) 0 0 0 z ∧
      Seam.Joint (wet d S.liquid 0 b i) (plate d S.solid 0 b) z axis 0 0 0 0 := by
  have h := plate_profile d S.solid S.solid.speed b
  rw [mul_zero,add_zero,←S.solid_base] at h
  exact normal_contact (wet_profile d S.liquid 0 b i) h S.liquid.density
    (div_pos S.solid.density (Solid.ratio_pos _ S.solid.speed)) z

theorem passing_joint (z : X) :
    Transfer S.gasStar (wet d S.water.post S.water.v b i) S.water.v 0 0 z ∧
      Seam.Joint S.gasStar (wet d S.water.post S.water.v b i) z axis S.water.v 0 0 0 := by
  have h := profile_layer (S.gas.after_layer S.liquid.load S.gasSignal 0 0 S.gas_signal)
  rw [S.fluid_base,←S.gas.transmit_v] at h
  exact normal_contact h (wet_profile d S.water.post S.water.v b i)
    (S.gas.out S.liquid.load).density S.water.post.density z

theorem driving_joint (h : S.Oriented) (z : X) :
    Transfer (wet d (S.water.out S.load) S.speed b i) (plate d S.solid S.speed b)
      S.speed 0 0 z ∧
    Seam.Joint (wet d (S.water.out S.load) S.speed b i) (plate d S.solid S.speed b)
      z axis S.speed 0 0 0 := by
  have k := plate_profile d S.solid h b
  rw [S.force,←S.solid_base] at k
  have l := wet_profile d (S.water.out S.load) S.speed b i
  rw [S.water.out_p] at l
  exact normal_contact l k (S.water.out S.load).density
    (div_pos S.solid.density (Solid.ratio_pos _ h)) z

theorem plate_wave (h : S.Oriented) (z : X) :
    Transfer (plate d S.solid S.speed b) (plate d S.solid 0 b) S.solid.c
      (S.solid.p*S.speed) 0 z :=
  ⟨plate_front d S.solid h b z,by rw [add_zero]; exact plate_heat d S.solid h b z,le_rfl⟩

theorem returning (h : 0 < S.water.delta S.load) (z : X) :
    Transfer (wet d S.water.post S.water.v b i) (wet d (S.water.out S.load) S.speed b i)
      (S.water.rear S.load) (S.water.reflectWork S.load) (S.water.reflectHeat S.load) z := by
  rw [Stack.speed,S.water.speed_shock S.load h.le,Incident.out,dif_neg (not_lt.mpr h.le),
    Incident.rear,Incident.reflectWork,Incident.reflectHeat,Incident.rise,max_eq_right h.le]
  exact wet_left d _ h _ b i z

theorem unchanged (h : S.water.delta S.load = 0) : S.water.out S.load = S.water.post := by
  rw [Incident.out,dif_neg (not_lt.mpr h.ge)]
  have eqn (x : ℝ) (hx : x = 0) : S.water.post.post x hx.ge = S.water.post := by
    subst x
    exact S.water.post.at_zero.2.2.2
  exact eqn _ h

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.air_joint
#print axioms Kasumi.Impact.Film.rest_joint
#print axioms Kasumi.Impact.Film.passing_joint
#print axioms Kasumi.Impact.Film.driving_joint
#print axioms Kasumi.Impact.Film.plate_wave
#print axioms Kasumi.Impact.Film.returning
#print axioms Kasumi.Impact.Film.unchanged
