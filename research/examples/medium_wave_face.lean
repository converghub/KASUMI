import medium_wave_weak

/-! At the plane both sides sample the same advected label. The moving
Euler currents agree, whereas the entropy current has a positive jump. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Wave
open Reaction Material MeasureTheory Set
open NormalTrace (j u localState)

def incidentField (U r : ℝ) (F : Profile) :=
  flow (U-mach r) (mach r) (upstream U 0 0) F

def transmittedField (U r : ℝ) (hr : 0 < r) (F : Profile) :=
  flow (U-mach r) (mach r) (downstream U 0 0 r hr.le) F

def compression (r : ℝ) := 3*(mach r)^2 / ((mach r)^2+2)

def source (k : Law) (D : ℝ) (L R : Field) (t y z : ℝ) :=
  match k with
  | .entropy =>
    FrontHeat.entropyFlux pistonGas normal D (R t (D*t) y z) -
    FrontHeat.entropyFlux pistonGas normal D (L t (D*t) y z)
  | _ => 0

def Interface (D r : ℝ) (L R : Field) : Prop :=
  ∀ t y z,
    let a := L t (D*t) y z
    let b := R t (D*t) y z
    a.v 1 = b.v 1 ∧ a.v 2 = b.v 2 ∧ b.ρ = compression r * a.ρ ∧
    FrontHeat.Admissible pistonGas normal D a b ∧
    FrontHeat.p pistonGas b - FrontHeat.p pistonGas a = push r ∧
    FrontHeat.rev pistonGas normal D a b = Sweep.reversible r ∧
    FrontHeat.shock pistonGas normal D a b = Reaction.heat r ∧ 0 < Reaction.heat r ∧
    0 < source .entropy D L R t y z

theorem current_jump (k : Law) {D : ℝ} {L R : Field} (t y z : ℝ)
    (h : FrontHeat.RH pistonGas normal D (L t (D*t) y z) (R t (D*t) y z)) :
    movingFlux k D (R t (D*t) y z) - movingFlux k D (L t (D*t) y z) =
      source k D L R t y z := by
  cases k with
  | mass =>
    have h' := h.mass
    simp only [j,normal_flux] at h'
    simp only [movingFlux,flux,amount,pressureTerm,source]
    linear_combination -h'
  | momentum i =>
    have h' := h.momentum i
    simp only [j,normal_flux] at h'
    fin_cases i <;>
      simp [normal,movingFlux,flux,amount,pressureTerm,source] at h' ⊢ <;>
      linear_combination -h'
  | energy =>
    have h' := h.energyFlux
    simp only [normal_flux] at h'
    simp only [movingFlux,flux,amount,pressureTerm,source]
    linear_combination -h'
  | entropy =>
    simp only [movingFlux,flux,amount,pressureTerm,source,FrontHeat.entropyFlux,j,normal_flux]
    ring

variable (U : ℝ) {r : ℝ} (hr : 0 < r) {F : Profile}

theorem compression_range (h : 0 < r) : 1 < compression r ∧ compression r < 3 := by
  have hm := mach_strict h
  unfold compression
  have hp : 0 < mach r ^ 2 + 2 := by positivity
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> nlinarith

theorem face_values (F : Profile) (t y z : ℝ) :
    incidentField U r F t ((U-mach r)*t) y z = upstream U (F (-(mach r*t),z)) 0 ∧
    transmittedField U r hr F t ((U-mach r)*t) y z =
      downstream U (F (-(mach r*t),z)) 0 r hr.le := by
  simp only [incidentField,transmittedField,flow,phase,sub_self,mul_zero,zero_sub]
  exact ⟨rfl,rfl⟩

theorem face_balance (F : Profile) :
    Interface (U-mach r) r (incidentField U r F) (transmittedField U r hr F) := by
  intro t y z
  obtain ⟨hL,hR⟩ := face_values U hr F t y z
  simp only [source,hL,hR]
  obtain ⟨h,hv,hs,hq,he⟩ := Sweep.compression_traces U (F (-(mach r*t),z)) 0 hr
  exact ⟨rfl,rfl,(mul_one _).symm,h,pressure_jump _ _ _ hr.le,hv,hs,hq,he⟩

theorem vorticity_jump (hF : ContDiff ℝ 1 F) (t y z : ℝ) :
    let x := (U-mach r)*t
    vorticityZ (incidentField U r F) t x y z =
      deriv (fun ξ => F (ξ,z)) (-(mach r*t)) ∧
    vorticityZ (transmittedField U r hr F) t x y z =
      compression r * vorticityZ (incidentField U r F) t x y z := by
  simp only [incidentField,transmittedField,curl_formula _ _ _ hF,phase,sub_self,mul_zero,
    zero_sub,upstream,downstream,compression,one_mul,and_self]

theorem vorticity_growth (hF : ContDiff ℝ 1 F) (t y z : ℝ)
    (hn : deriv (fun ξ => F (ξ,z)) (-(mach r*t)) ≠ 0) :
    |vorticityZ (incidentField U r F) t ((U-mach r)*t) y z| <
      |vorticityZ (transmittedField U r hr F) t ((U-mach r)*t) y z| := by
  obtain ⟨hi,ho⟩ := vorticity_jump U hr hF t y z
  have hp := (compression_range hr).1
  rw [ho,hi,abs_mul,abs_of_pos (zero_lt_one.trans hp)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr hn) hp

theorem weak_balance (hF : ContDiff ℝ 1 F) (k : Law) :
    let L := incidentField U r F
    let R := transmittedField U r hr F
    WeakSection (U-mach r) L R k (source k (U-mach r) L R) := by
  refine current_balance k (inlet_flux U 0 0 r) (receiver_flux U 0 0 hr.le) hF ?_
  intro t y z
  exact current_jump k t y z (face_balance U hr F t y z).2.2.2.1.1

end Kasumi.FreeBoundary.Medium.Wave
end
#print axioms Kasumi.FreeBoundary.Medium.Wave.current_jump
#print axioms Kasumi.FreeBoundary.Medium.Wave.compression_range
#print axioms Kasumi.FreeBoundary.Medium.Wave.face_values
#print axioms Kasumi.FreeBoundary.Medium.Wave.face_balance
#print axioms Kasumi.FreeBoundary.Medium.Wave.vorticity_jump
#print axioms Kasumi.FreeBoundary.Medium.Wave.vorticity_growth
#print axioms Kasumi.FreeBoundary.Medium.Wave.weak_balance
