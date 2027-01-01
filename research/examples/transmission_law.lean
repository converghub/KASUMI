import free_elastic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Longitudinal restriction of the objective elastic model. Reference
pressure is one. J is the normal stretch, rho the reference density.
The inverse pressure law extends up to mu = 3. Only the subrange
4 mu ≤ 3 is used for unconditional dissipation under compression. -/
noncomputable section
namespace Kasumi.Transmission
open Coupled Set

structure Medium where
  rho : ℝ
  mu : ℝ
  density : 0 < rho
  rigidity : 0 ≤ mu
  cap : mu ≤ 3

def axial (x : ℝ) : Mat := ![![x,0,0],![0,1,0],![0,0,1]]

def stored (a : Medium) (x : ℝ) := 1 / x + a.mu * (x^2 - 1)^2 / 3

def pressure (a : Medium) (x : ℝ) := 1 / x^2 + 4*a.mu/3*x*(1-x^2)

theorem reduction (a : Medium) (x : ℝ) :
    jac (axial x) = x ∧
    stored a x = 1 / x + a.mu * FreeBoundary.elastic (axial x) ∧
    pressure a x = 1 / x^2 - a.mu * FreeBoundary.piola (axial x) 0 0 ∧
    FreeBoundary.piola (axial x) 1 0 = 0 ∧ FreeBoundary.piola (axial x) 2 0 = 0 := by
  simp [stored,pressure,jac,Matrix.det_fin_three,axial,FreeBoundary.elastic,
    FreeBoundary.piola,FreeBoundary.shearStrain,FreeBoundary.deviator,stretch,
    gram,contract,trace,eye,Fin.sum_univ_three]
  constructor <;> ring

theorem prestress (a : Medium) : pressure a 1 = 1 := by simp [pressure]

theorem stiffness (a : Medium) {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (hy : y ∈ Ioc (0:ℝ) 1) (h : x ≤ y) : y-x ≤ pressure a x - pressure a y := by
  have hx' := hx.1
  have hy' := hy.1
  have h₁ : 1 ≤ 1 / (x^2*y) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    simpa using mul_le_mul (pow_le_one₀ hx'.le hx.2 (n := 2)) hy.2 hy'.le zero_le_one
  have h₂ : 1 ≤ 1 / (x*y^2) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    simpa using mul_le_mul hx.2 (pow_le_one₀ hy'.le hy.2 (n := 2)) (sq_nonneg y) zero_le_one
  have hm := a.rigidity
  have hk : 0 ≤ 4*a.mu/3*(x^2+x*y+y^2) := by positivity
  have hf : pressure a x - pressure a y =
      (y-x)*(1/(x^2*y) + 1/(x*y^2) + 4*a.mu/3*(x^2+x*y+y^2)-4*a.mu/3) := by
    unfold pressure
    field_simp
    ring
  rw [hf]
  apply le_mul_of_one_le_right (sub_nonneg.mpr h)
  rcases le_total 1 (x^2+x*y+y^2) with hs | hs
  · linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hs hm]
  have hp : 3*(x*y) ≤ 1 := by nlinarith only [sq_nonneg (x-y),hs]
  have hf₁ : 3 ≤ 1/(x^2*y) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hp,mul_le_mul_of_nonneg_right hx.2 (mul_pos hx' hy').le]
  have hf₂ : 3 ≤ 1/(x*y^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hp,mul_le_mul_of_nonneg_right hy.2 (mul_pos hx' hy').le]
  linarith only [hf₁,hf₂,hk,a.cap]

theorem falling (a : Medium) : StrictAntiOn (pressure a) (Ioc 0 1) := by
  intro x hx y hy h
  linarith only [stiffness a hx hy h.le,h]

theorem has_stretch (a : Medium) {p : ℝ} (hp : 1 ≤ p) :
    ∃ x ∈ Ioc (0:ℝ) 1, pressure a x = p := by
  have h : 0 < p := zero_lt_one.trans_le hp
  have h0 : 0 < 1/p := by positivity
  have h1 : 1/p ≤ 1 := (div_le_iff₀ h).mpr (by simpa)
  have hl : p ≤ pressure a (1/p) := by
    have hm := a.rigidity
    have hh : 0 ≤ 1 - (1/p)^2 := sub_nonneg.mpr (pow_le_one₀ h0.le h1)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [show 1/(1/p)^2 = p^2 by field_simp]
    nlinarith
  have hc : ContinuousOn (pressure a) (Icc (1/p) 1) :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (h0.trans_le hx.1).ne')).add
      (show Continuous (fun x : ℝ => 4*a.mu/3*x*(1-x^2)) by fun_prop).continuousOn
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' h1 hc
    (show p ∈ Icc (pressure a 1) (pressure a (1/p)) from ⟨by rwa [prestress],hl⟩)
  exact ⟨x,⟨h0.trans_le hx.1,hx.2⟩,he⟩

def J (a : Medium) (p : ℝ) : ℝ :=
  if h : 1 ≤ p then (has_stretch a h).choose else 1

theorem stretch_spec (a : Medium) {p : ℝ} (hp : 1 ≤ p) :
    J a p ∈ Ioc (0:ℝ) 1 ∧ pressure a (J a p) = p := by
  rw [J,dif_pos hp]
  exact (has_stretch a hp).choose_spec

theorem J_base (a : Medium) : J a 1 = 1 := by
  have h := stretch_spec a (le_refl 1)
  exact (falling a).injOn h.1 ⟨zero_lt_one,le_rfl⟩ (h.2.trans (prestress a).symm)

theorem J_falls (a : Medium) : StrictAntiOn (J a) (Ici 1) := by
  intro p hp q hq hpq
  obtain ⟨hx,hp'⟩ := stretch_spec a hp
  obtain ⟨hy,hq'⟩ := stretch_spec a hq
  by_contra! hn
  linarith only [stiffness a hx hy hn,hp',hq',hpq,hn]

theorem J_cont (a : Medium) : ContinuousOn (J a) (Ici 1) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  obtain ⟨hx,hp'⟩ := stretch_spec a hp
  obtain ⟨hy,hq'⟩ := stretch_spec a hq
  rcases le_total p q with h|h
  · have hj := (J_falls a).antitoneOn hp hq h
    rw [abs_of_nonneg (sub_nonneg.mpr hj),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [stiffness a hy hx hj,hp',hq']
  · have hj := (J_falls a).antitoneOn hq hp h
    rw [abs_of_nonpos (sub_nonpos.mpr hj),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [stiffness a hx hy hj,hp',hq']

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.reduction
#print axioms Kasumi.Transmission.prestress
#print axioms Kasumi.Transmission.stiffness
#print axioms Kasumi.Transmission.falling
#print axioms Kasumi.Transmission.has_stretch
#print axioms Kasumi.Transmission.stretch_spec
#print axioms Kasumi.Transmission.J_base
#print axioms Kasumi.Transmission.J_falls
#print axioms Kasumi.Transmission.J_cont
