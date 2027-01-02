import medium_swell_recover
import medium_moving_bound
import medium_mixed_path

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-- Unit kinetic mass, without a floor in the Hilbert norm. -/
def transverse := (Real.sqrt tailMass)⁻¹ • streamAll
def swellMode := streamEmbed (vec2 1 1) + transverse
def swellRead (v : Ocean) := ⟪gram swellL lake swellMode,v⟫

theorem transverse_pick : streamPick transverse = 0 := by
  rw [transverse,map_smul,stream_all_pick,smul_zero]

theorem swell_pick : streamPick swellMode = vec2 1 1 := by
  rw [swellMode,map_add,stream_pick_embed,transverse_pick,add_zero]

theorem transverse_mass : ordinary swellL lake transverse transverse = 1 := by
  have he : ordinary swellL lake streamAll streamAll = tailMass := by
    rw [tailMass,ordinary_integral,ordinary_integral]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Fin.sum_univ_three,swell_value,stream_all_pick,stream_vertical,stream_transverse]
    simp [displ,streamL,duo_value,stream_all_pick]
  have h := Real.sq_sqrt tail_mass_pos.le
  rw [transverse,map_smul,map_smul,ContinuousLinearMap.smul_apply,he,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← pow_two,inv_pow,h,inv_mul_cancel₀ tail_mass_pos.ne']

theorem transverse_read : swellRead transverse = 1 := by
  rw [swellRead,gram_inner,swellMode,map_add,ContinuousLinearMap.add_apply,
    swell_mass,transverse_pick,map_zero,zero_add,transverse_mass]

def swellPort (d : Duo) : Port Ocean where
  μ := Measure.dirac 0
  finite := inferInstance
  K := {0}
  compact := isCompact_singleton
  inside := by simp
  probe := fun _ => axialCarrier d
  smooth := contDiff_const
  wind := fun _ => 0
  regular := contDiff_const

def swellBase (M : ℝ) : System Ocean :=
  ⟨swellL,lake,pulse M 0 swellMode,fun i => swellPort (channel i),1,by norm_num,
    baseline swellL lake⟩

def swell (M : ℝ) := weighted (swellBase M)
def swellLift (M : ℝ) := barrierLift (swellBase M) swellBarrier
def swellWind (M : ℝ) := incident M • transverse
def swellPush (M : ℝ) (v : Ocean) := Reaction.push (incident M - swellRead v)

theorem swell_channel (v : Ocean) (i : Fin 4) :
    ⟪gram swellL lake (axialCarrier (channel i)),v⟫ = ⟪channel i,streamPick v⟫ := by
  rw [gram_inner,axial_test]

theorem swell_load (M : ℝ) (v : Ocean) (z : Book) :
    applied (swell M) v z = swellPush M v • gram swellL lake swellMode -
      factor (swell M) z • ∑ i, ⟪channel i,streamPick v⟫ • gram swellL lake (axialCarrier (channel i)) := by
  simp only [swell,applied,weighted,massPort,swellBase,Port.load,Port.drag,swellPort,pulse,
    integral_dirac,swellPush,swellRead,inner_zero_right,add_zero,swell_channel]

theorem swell_load_test (M : ℝ) (v : Ocean) (z : Book) :
    ⟪applied (swell M) v z,swellWind M⟫ = swellPush M v * incident M := by
  have hr : ⟪gram swellL lake swellMode,transverse⟫ = 1 := transverse_read
  rw [swell_load,swellWind,real_inner_smul_right,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,hr,sum_inner]
  simp [real_inner_smul_left,swell_channel,transverse_pick,mul_comm]

theorem swell_free (M : ℝ) (q : Ocean) (hq : q ∈ Good swellL lake.region) :
    work swellL lake q (swellWind M) = 0 := by
  rw [← stress_work _ _ hq,swell_pairing hq,swellWind,map_smul,transverse_pick,smul_zero,
    inner_zero_right]

theorem swell_supply (M : ℝ) (v : Ocean) (z : Book) :
    (swell M).inlet.input v + (swell M).inlet.shock v ≤
      (swell M).inlet.rev v + ⟪applied (swell M) v z,swellWind M⟫ := by
  rw [swell_load_test]
  simpa only [swell,weighted,swellBase,massPort,pulse,Port.input,Port.shock,Port.rev,
    integral_dirac,inner_zero_right,add_zero,swellRead,swellPush] using
    receiver_work (incident M) (swellRead v)

theorem swell_budget {M T t : ℝ} {x : ℝ → State Ocean}
    (hx : OrdinaryMotion (swell M) 0 0 T x) (ht : t ∈ Icc 0 T) :
    ordinary swellL lake ((x t).2.1-swellWind M) ((x t).2.1-swellWind M) / 2 +
      stored swellL lake (x t).1 + heat (x t).2.2 + (x t).2.2.2.1 ≤ 16 + (incident M)^2/2 := by
  have hw := moving_bound (S:=swell M) (swellWind M) (swell_free M) (swell_supply M) hx ht
  refine hw.trans_eq ?_
  change ordinary swellL lake (0-swellWind M) (0-swellWind M) / 2 +
    stored swellL lake 0 = _
  rw [swell_rest,zero_sub,map_neg,map_neg,ContinuousLinearMap.neg_apply,neg_neg,
    swellWind,map_smul,map_smul,ContinuousLinearMap.smul_apply,transverse_mass]
  simp only [smul_eq_mul]
  ring

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.transverse_pick
#print axioms Kasumi.FreeBoundary.Medium.swell_pick
#print axioms Kasumi.FreeBoundary.Medium.transverse_mass
#print axioms Kasumi.FreeBoundary.Medium.transverse_read
#print axioms Kasumi.FreeBoundary.Medium.swell_channel
#print axioms Kasumi.FreeBoundary.Medium.swell_load
#print axioms Kasumi.FreeBoundary.Medium.swell_load_test
#print axioms Kasumi.FreeBoundary.Medium.swell_free
#print axioms Kasumi.FreeBoundary.Medium.swell_supply
#print axioms Kasumi.FreeBoundary.Medium.swell_budget
