import medium_swell_pulse

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def axialMass := ∫ x : Vec, ((x 0)^4/4) ∂lake.mass

theorem axial_mass (v w : Duo) :
    ordinary axialL lake v w =
      axialMass * v 0 * w 0 + mass2 lake * v 1 * w 1 := by
  have he (x : Vec) : (∑ i, displ axialL v x i * displ axialL w x i) =
      ((x 0)^4/4) * (v 0 * w 0) + profile (x 0)^2 * (v 1 * w 1) := by
    simp [Fin.sum_univ_three,axial_value]
    ring
  have ha := mass_integrable lake (show Continuous (fun x : Vec => (x 0)^4/4) by fun_prop)
  have hc : Continuous (fun x : Vec => profile (x 0)) :=
    profile_smooth.continuous.comp (continuous_apply 0)
  have hp := mass_integrable lake (hc.pow 2)
  rw [ordinary_integral]
  simp_rw [he]
  rw [integral_add (ha.mul_const _) (hp.mul_const _),integral_mul_const,
    integral_mul_const,axialMass,mass2]
  ring

def crossSpeed := ordinary swellL lake transverse
def swellCoords : Ocean →L[ℝ] Trio := streamPick.prod crossSpeed
def swellPut : Trio →L[ℝ] Ocean :=
  oceanEmbed.comp (ContinuousLinearMap.fst ℝ Duo ℝ) +
    (ContinuousLinearMap.snd ℝ Duo ℝ).smulRight transverse

theorem swell_coordinates (v : Duo) (c : ℝ) :
    swellCoords (streamEmbed v + c • transverse) = (v,c) := by
  change (streamPick _,ordinary swellL lake transverse _) = _
  rw [map_add,stream_pick_embed,map_smul,transverse_pick,smul_zero,add_zero,map_add,map_smul,
    transverse_mass,ordinary_swap _ _ transverse (streamEmbed _),swell_mass,
    transverse_pick,map_zero,zero_add,smul_eq_mul,mul_one]

theorem swell_left (v : Trio) : swellCoords (swellPut v) = v := swell_coordinates v.1 v.2

theorem swell_reading (v : Ocean) :
    swellRead v = axialMass * streamPick v 0 + mass2 lake * streamPick v 1 + crossSpeed v := by
  rw [swellRead,gram_inner,swellMode,map_add,ContinuousLinearMap.add_apply,swell_mass,
    axial_mass,vec2_zero,vec2_one,mul_one,mul_one]
  rfl

def swellForce (q v : Duo) (z : Book) :=
  (1 + max (heat z) 0) • ∑ i, ⟪channel i,v⟫ • channel i + stress axialL lake q

def swellInverse := solveMass (physical axial_visible)

theorem swell_inverse (d : Duo) :
    axialMass * swellInverse d 0 = d 0 ∧ mass2 lake * swellInverse d 1 = d 1 := by
  have h (w : Duo) : ordinary axialL lake (swellInverse d) w = ⟪d,w⟫ := by
    rw [ordinary_integral,← physical_mass axial_visible,swellInverse,solve_work]
  have h0 := h (vec2 1 0)
  have h1 := h (vec2 0 1)
  rw [real_inner_comm] at h0 h1
  simp only [axial_mass,vec2_zero,vec2_one,vec2_work,mul_zero,mul_one,one_mul,zero_mul,
    zero_add,add_zero] at h0 h1
  exact ⟨h0,h1⟩

theorem swell_damping (q v : Duo) (z : Book) :
    let g := 1 + max (heat z) 0
    swellForce q v z 0 = g*(3*v 0 + 17*v 1/4) + stress axialL lake q 0 ∧
    swellForce q v z 1 = g*(17*v 0/4 + 121*v 1/16) + stress axialL lake q 1 := by
  have he (j : Fin 2) : swellForce q v z j =
      mixedDamping v z j + stress axialL lake q j := by
    have hs (f : Fin 4 → Duo) : (∑ i, f i) j = ∑ i, f i j :=
      map_sum (EuclideanSpace.proj (𝕜:=ℝ) j) f Finset.univ
    simp [swellForce,hs,readout_eq,mixedDamping,readout,mul_comm]
  simp only [he,(mixed_damping v z).1,(mixed_damping v z).2,and_self]

theorem swell_accel (M : ℝ) (q v : Ocean) (z : Book) :
    (swellLift M).accel (q,v,z) =
      swellPush M v • swellMode - axialCarrier (swellForce (streamPick q) (streamPick v) z) := by
  change applied (swellBase M) (gram swellL lake v) z -
    axialCarrier (stress axialL lake (axialRead (gram swellL lake q))) = _
  rw [axial_read]
  simp only [applied,swellBase,pulse,swellPort,Port.load,Port.drag,integral_dirac,inner_zero_right,
    add_zero,gram_flip,swellPush,swellRead,gram_inner,axial_test,factor,one_mul,swellForce,
    map_add,map_smul,map_sum,sub_sub]

theorem swell_mode_put : swellPut (vec2 1 1,1) = swellMode := by
  change streamEmbed (vec2 1 1) + (1:ℝ) • transverse = _
  rw [one_smul]
  rfl

theorem swell_carrier_put (d : Duo) : swellPut (swellInverse d,0) = axialCarrier d := by
  change oceanEmbed (swellInverse d) + (0:ℝ) • transverse = _
  rw [zero_smul,add_zero]
  rfl

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.axial_mass
#print axioms Kasumi.FreeBoundary.Medium.swell_coordinates
#print axioms Kasumi.FreeBoundary.Medium.swell_left
#print axioms Kasumi.FreeBoundary.Medium.swell_reading
#print axioms Kasumi.FreeBoundary.Medium.swell_inverse
#print axioms Kasumi.FreeBoundary.Medium.swell_damping
#print axioms Kasumi.FreeBoundary.Medium.swell_accel
#print axioms Kasumi.FreeBoundary.Medium.swell_mode_put
#print axioms Kasumi.FreeBoundary.Medium.swell_carrier_put
