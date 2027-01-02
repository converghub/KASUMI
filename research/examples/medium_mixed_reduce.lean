import medium_mixed_pulse
import medium_ribbon_tail
import medium_ribbon_force
import medium_feedback

/-! An exact reduction for a compressive pulse with active transverse motion.
The infinitely many strips share an amplitude. Their mass contributes to the
inlet velocity, which changes both the pressure and the heat production. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

def oceanRibbon : Ribbon streamL :=
  ⟨streamPick,streamEmbed,stream_visible,stream_triangular,stream_unit,stream_vertical,stream_solid⟩

def tailMass := ordinary streamL lake streamAll streamAll

def readMixed (v : Duo) (c : ℝ) := mass1 lake * v 0 + mass2 lake * v 1 + tailMass * c

def packOcean (v : Duo) (c : ℝ) := streamEmbed v + c • streamAll

def mixedBase (M : ℝ) := launched (traced oceanRibbon) M 0 mixedMode

def mixedLift (M : ℝ) := feedbackLift (mixedBase M) (ribbonFeedback oceanRibbon)

def mixedPush (M : ℝ) (v : Duo) (c : ℝ) := Reaction.push (incident M - readMixed v c)

def mixedDamping (v : Duo) (z : Book) (j : Fin 2) :=
  (1 + max (heat z) 0) * ∑ i, channel i j * readout (channel i) v

def mixedAccel (M : ℝ) (q v : Duo) (c : ℝ) (z : Book) :=
  vec2 0 (mixedPush M v c) - invert2 lake 0 (mixedDamping v z 0)
    (mixedDamping v z 1 + (momentA lake * q 1 + momentB lake * (q 1)^3))

def mixedRates (M : ℝ) (v : Duo) (c : ℝ) (z : Book) : Book :=
  let u := readMixed v c
  let s := incident M - u
  (fun i => (1 + max (heat z) 0) * (readout (channel i) v)^2,
    Reaction.heat s, Sweep.reversible s, Sweep.supply (incident M) u)

theorem pack_pick (v : Duo) (c : ℝ) : streamPick (packOcean v c) = v := by
  simp [packOcean,stream_pick_embed,stream_all_pick]

theorem ocean_mass (a : Duo) (w : Ocean) :
    ordinary streamL lake (streamEmbed a) w = ordinary duoKernel lake a (streamPick w) :=
  ribbon_mass oceanRibbon a w

theorem ocean_orthogonal (a : Duo) : ordinary streamL lake (streamEmbed a) streamAll = 0 := by
  rw [ocean_mass,stream_all_pick,map_zero]

theorem tail_mass_pos : 0 < tailMass := by
  have h := mixed_coupling
  rw [mixedMode,map_add,inner_add_left,gram_inner,ocean_orthogonal,zero_add,gram_inner] at h
  exact h

theorem mixed_reading (v : Duo) (c : ℝ) :
    ⟪mixedMode,gram streamL lake (packOcean v c)⟫ = readMixed v c := by
  rw [gram_flip,mixedMode,map_add (ordinary streamL lake),ContinuousLinearMap.add_apply,
    ocean_mass,pack_pick,ordinary_integral duoKernel,← physical_mass duo_visible,duo_mass,
    physical_zero,vec2_zero,vec2_one,packOcean,map_add,map_smul,smul_eq_mul,
    ordinary_swap streamL lake streamAll (streamEmbed v),ocean_orthogonal,readMixed,tailMass]
  ring

theorem mixed_channel (d v : Duo) (c : ℝ) :
    ⟪carrier oceanRibbon d,gram streamL lake (packOcean v c)⟫ = readout d v := by
  rw [gram_flip,carrier_test]
  change ⟪d,streamPick (packOcean v c)⟫ = _
  rw [pack_pick,readout_eq]

theorem mixed_rates (M : ℝ) (v : Duo) (c : ℝ) (z : Book) :
    changes (mixedPulse oceanRibbon M) (packOcean v c) z = mixedRates M v c z := by
  rw [mixedPulse,weighted_changes]
  simp only [changes,Port.loss,Port.rev,Port.input,Port.shock,launched,pulse,traced,tracePort,
    factor,mixedRates,one_mul,inner_zero_right,add_zero,integral_dirac,mixed_reading,mixed_channel]

def oceanEmbed : Duo →L[ℝ] Ocean :=
  (EuclideanSpace.proj (𝕜:=ℝ) 0).smulRight (oceanMode 0) +
    (EuclideanSpace.proj (𝕜:=ℝ) 1).smulRight (oceanMode 1)

theorem ocean_embed_apply (v : Duo) : oceanEmbed v = streamEmbed v := rfl

def oceanCarrier := oceanEmbed.comp (solveMass (physical duo_visible))

theorem ocean_carrier_apply (v : Duo) : oceanCarrier v = carrier oceanRibbon v := rfl

theorem mixed_drag (v : Duo) (z : Book) (k : ℝ) :
    (1 + max (heat z) 0) • ∑ i, readout (channel i) v • carrier oceanRibbon (channel i) +
      k • shearProbe oceanRibbon =
    streamEmbed (invert2 lake 0 (mixedDamping v z 0) (mixedDamping v z 1 + k)) := by
  have he : (1 + max (heat z) 0) • ∑ i, readout (channel i) v • channel i + k • vec2 0 1 =
      vec2 (mixedDamping v z 0) (mixedDamping v z 1 + k) := by
    have hs (f : Fin 4 → Duo) (j : Fin 2) : (∑ i, f i) j = ∑ i, f i j :=
      map_sum (EuclideanSpace.proj (𝕜:=ℝ) j) f Finset.univ
    ext j
    fin_cases j <;> simp [mixedDamping,hs,vec2_zero,vec2_one,mul_comm]
  have h := congrArg oceanCarrier he
  simp only [map_add,map_smul,map_sum,ocean_carrier_apply] at h
  rw [shearProbe,h,carrier,invert2_eq,physical_zero]
  rfl

theorem mixed_stress (q : Duo) (h : ℝ) :
    shearForce oceanRibbon (gram streamL lake (packOcean q h)) =
      (momentA lake * q 1 + momentB lake * (q 1)^3) • shearProbe oceanRibbon := by
  rw [shearForce,shear_observation]
  simp only [oceanRibbon,pack_pick]

theorem mixed_force (M : ℝ) (v : Duo) (c : ℝ) (z : Book) :
    applied (mixedBase M) (gram streamL lake (packOcean v c)) z =
      mixedPush M v c • mixedMode -
      (1 + max (heat z) 0) • ∑ i, readout (channel i) v • carrier oceanRibbon (channel i) := by
  simp only [applied,Port.load,Port.drag,mixedBase,launched,pulse,traced,tracePort,factor,
    mixedPush,one_mul,inner_zero_right,add_zero,integral_dirac,mixed_reading,mixed_channel]

theorem mixed_difference (p : ℝ) (u : Duo) :
    p • mixedMode - streamEmbed u = packOcean (vec2 0 p - u) p := by
  have hp : vec2 0 p = p • vec2 0 1 := by
    ext i
    fin_cases i <;> simp [vec2_zero,vec2_one]
  rw [packOcean,hp,mixedMode,smul_add,← ocean_embed_apply (p • vec2 0 1 - u),
    map_sub,map_smul,ocean_embed_apply,ocean_embed_apply]
  abel

theorem mixed_reduction (M : ℝ) (q v : Duo) (h c : ℝ) (z : Book) :
    drift (mixedLift M) (packOcean q h,packOcean v c,z) =
      (packOcean v c,packOcean (mixedAccel M q v c z) (mixedPush M v c),mixedRates M v c z) := by
  refine Prod.ext rfl (Prod.ext ?_ (mixed_rates M v c z))
  change applied (mixedBase M) (gram streamL lake (packOcean v c)) z -
    shearForce oceanRibbon (gram streamL lake (packOcean q h)) = packOcean _ _
  rw [mixed_force,mixed_stress,sub_sub,mixed_drag,mixed_difference,mixedAccel]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.pack_pick
#print axioms Kasumi.FreeBoundary.Medium.ocean_mass
#print axioms Kasumi.FreeBoundary.Medium.ocean_orthogonal
#print axioms Kasumi.FreeBoundary.Medium.tail_mass_pos
#print axioms Kasumi.FreeBoundary.Medium.mixed_reading
#print axioms Kasumi.FreeBoundary.Medium.mixed_channel
#print axioms Kasumi.FreeBoundary.Medium.mixed_rates
#print axioms Kasumi.FreeBoundary.Medium.ocean_embed_apply
#print axioms Kasumi.FreeBoundary.Medium.ocean_carrier_apply
#print axioms Kasumi.FreeBoundary.Medium.mixed_drag
#print axioms Kasumi.FreeBoundary.Medium.mixed_stress
#print axioms Kasumi.FreeBoundary.Medium.mixed_force
#print axioms Kasumi.FreeBoundary.Medium.mixed_difference
#print axioms Kasumi.FreeBoundary.Medium.mixed_reduction
