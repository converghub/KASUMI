import ImpactCrystalSystem
import ImpactCrystalSpectrum

/-! The eigenvalues of the vector-valued acoustic response are the
longitudinal and shear stiffnesses. The moving-current kernel adds the
stationary entropy mode. Both transverse polarizations have the same
speed, so strict hyperbolicity of all seven families is not asserted. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

theorem orthogonal_exists (ν : Vec) : ∃ a : Vec, a ≠ 0 ∧ dot ν a = 0 := by
  by_cases h : ν 0 = 0
  · refine ⟨![1,0,0],fun he => ?_,?_⟩
    · simpa using congrFun he 0
    simp [dot,Fin.sum_univ_three,h]
  refine ⟨![-ν 1,ν 0,0],fun he => ?_,?_⟩
  · exact h (by simpa using congrFun he 1)
  simp [dot,Fin.sum_univ_three]
  ring

variable {A : Crystal} {ν a : Vec} {C I : ℝ}

theorem acoustic_projection (hn : dot ν ν = 1) (A : Crystal) (C : ℝ) (a : Vec) :
    dot ν (acoustic A ν C a) = C * dot ν a := by
  have e (i : Axis) : ν i * acoustic A ν C a i =
      C * dot ν a * (ν i * ν i) + A.μ * (ν i * tangent ν a i) := by
    rw [acoustic]
    ring
  rw [dot]
  simp only [e,sum_add_distrib,←mul_sum]
  rw [show (∑ i, ν i * ν i) = 1 from hn,
    show (∑ i, ν i * tangent ν a i) = 0 from tangent_dot hn a]
  ring

theorem acoustic_modes (hn : dot ν ν = 1) (ha : a ≠ 0)
    (he : ∀ i, acoustic A ν C a i = I*a i) : I = C ∨ I = A.μ := by
  have hx := acoustic_projection hn A C a
  have h : dot ν (acoustic A ν C a) = I * dot ν a := by
    simp only [dot,he,mul_sum,mul_left_comm (ν _) I]
  by_cases hz : dot ν a = 0
  · right
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h'
      exact ha (funext h')
    have hp := he i
    simp only [acoustic,tangent,hz,mul_zero,zero_mul,zero_add,sub_zero] at hp
    exact mul_right_cancel₀ hi hp.symm
  exact Or.inl (mul_right_cancel₀ hz (h.symm.trans hx))

theorem longitudinal_polarization (hne : A.μ ≠ C)
    (he : ∀ i, acoustic A ν C a i = C*a i) :
    ∀ i, a i = dot ν a * ν i := by
  intro i
  have h := he i
  unfold acoustic tangent at h
  have hp : (A.μ-C) * (a i - dot ν a * ν i) = 0 := by linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne))

theorem acoustic_iff (hn : dot ν ν = 1) (A : Crystal) (C I : ℝ) :
    (∃ a, a ≠ 0 ∧ ∀ i, acoustic A ν C a i = I*a i) ↔ I = C ∨ I = A.μ := by
  constructor
  · rintro ⟨a,ha,he⟩
    exact acoustic_modes hn ha he
  rintro (rfl|rfl)
  · refine ⟨ν,?_,fun i => ?_⟩
    · intro h
      simp [h,dot] at hn
    rw [acoustic,tangent,hn]
    ring
  obtain ⟨a,ha,h⟩ := orthogonal_exists ν
  refine ⟨a,ha,fun i => ?_⟩
  rw [acoustic,tangent,h]
  ring

variable {u : Caloric} {δ s T : ℝ}

theorem plane_dispersion (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0) (ht : 0 < T)
    (v : Vec) (L : ℝ) :
    PlaneSpeed A ν u L (offset ν δ) v s ↔ L = 0 ∨ L^2 = C ∨ L^2 = A.μ := by
  rw [←acoustic_iff hn]
  constructor
  · rintro ⟨a,b,c,hne,h⟩
    obtain ⟨hk,hm,he⟩ := (kernel_iff hn hg ht L v a b c).mp h
    by_cases ha : a = 0
    · have hb : b = 0 := by
        funext i
        simp only [hk,ha,Pi.zero_apply,mul_zero]
      have hc := (hne.resolve_left (not_not.mpr ha)).resolve_left (not_not.mpr hb)
      exact Or.inl (he.resolve_right hc)
    exact Or.inr ⟨a,ha,hm⟩
  rintro (rfl|⟨a,ha,h⟩)
  · refine ⟨0,0,1,Or.inr (Or.inr one_ne_zero),(kernel_iff hn hg ht _ _ _ _ _).mpr ?_⟩
    simp [acoustic,tangent,dot]
  exact ⟨a,fun i => -L*a i,0,Or.inl ha,(kernel_iff hn hg ht _ _ _ _ _).mpr
    ⟨fun _ => rfl,h,Or.inr rfl⟩⟩

def shearSpeed (A : Crystal) := Real.sqrt A.μ

theorem shear_speed_pos (A : Crystal) : 0 < shearSpeed A := Real.sqrt_pos.mpr A.shear

theorem shear_speed_sq (A : Crystal) : shearSpeed A ^ 2 = A.μ := Real.sq_sqrt A.shear.le

theorem plane_spectrum (hn : dot ν ν = 1) (A : Crystal) {d : ℝ} (hd : 0 < d)
    (z : ℝ) (hδ : δ = 0 ∨ δ = d) (v : Vec) (L : ℝ) :
    PlaneSpeed A ν (modified A d z) L (offset ν δ) v (entropyAt A d z δ) ↔
      L = 0 ∨ L = sound A δ ∨ L = -sound A δ ∨ L = shearSpeed A ∨ L = -shearSpeed A := by
  rw [plane_dispersion hn (trace_gibbs A hd z hδ) (temperature_pos A δ),
    ←shear_speed_sq A,sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg,or_assoc]

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.orthogonal_exists
#print axioms Kasumi.Impact.CrystalStability.acoustic_projection
#print axioms Kasumi.Impact.CrystalStability.acoustic_modes
#print axioms Kasumi.Impact.CrystalStability.longitudinal_polarization
#print axioms Kasumi.Impact.CrystalStability.acoustic_iff
#print axioms Kasumi.Impact.CrystalStability.plane_dispersion
#print axioms Kasumi.Impact.CrystalStability.shear_speed_pos
#print axioms Kasumi.Impact.CrystalStability.shear_speed_sq
#print axioms Kasumi.Impact.CrystalStability.plane_spectrum
