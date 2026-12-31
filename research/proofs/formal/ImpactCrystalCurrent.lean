import ImpactCrystalEnergy

/-! Longitudinal Eulerian subsystem. The three currents through a plane
moving with speed L are mass, normal momentum and total energy. Tangential
velocity is frozen, with specific kinetic energy k. Linearization is with
respect to (specific volume, normal velocity, specific entropy). -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def massFlux (L τ w _s : ℝ) := (w-L)/τ

def impulseFlux (A : Crystal) (u : Caloric) (L τ w s : ℝ) :=
  massFlux L τ w s * w + pressure A u τ s

def powerFlux (A : Crystal) (u : Caloric) (k L τ w s : ℝ) :=
  massFlux L τ w s * (energy A u τ s + w^2/2 + k) + pressure A u τ s * w

def line (f : ℝ → ℝ → ℝ → ℝ) (τ w s a b c t : ℝ) :=
  f (τ+t*a) (w+t*b) (s+t*c)

def NullWave (A : Crystal) (u : Caloric) (k L τ w s a b c : ℝ) : Prop :=
  HasDerivAt (line (massFlux L) τ w s a b c) 0 0 ∧
  HasDerivAt (line (impulseFlux A u L) τ w s a b c) 0 0 ∧
  HasDerivAt (line (powerFlux A u k L) τ w s a b c) 0 0

def Characteristic (A : Crystal) (u : Caloric) (k L τ w s : ℝ) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ NullWave A u k L τ w s a b c

variable {A : Crystal} {u : Caloric} {τ s T C M : ℝ}

theorem mass_derivative (ht : 0 < τ) (L w s a b c : ℝ) :
    HasDerivAt (line (massFlux L) τ w s a b c)
      ((b - massFlux L τ w s * a) / τ) 0 := by
  apply (((affine_rate w b 0).sub_const L).div (affine_rate τ a 0) (by simpa using ht.ne')).congr_deriv
  simp only [massFlux,zero_mul,add_zero]
  field_simp
  left
  ring

theorem flux_derivatives (h : Gibbs A u τ s T C M) (ht : 0 < τ) (k L w a b c : ℝ) :
    let j := massFlux L τ w s
    let r := (b-j*a)/τ
    let p := pressure A u τ s
    let e := energy A u τ s + w^2/2 + k
    HasDerivAt (line (massFlux L) τ w s a b c) r 0 ∧
    HasDerivAt (line (impulseFlux A u L) τ w s a b c) (r*w+j*b-(C*a+M*c)) 0 ∧
    HasDerivAt (line (powerFlux A u k L) τ w s a b c)
      (r*e+j*(-p*a+T*c+w*b)-(C*a+M*c)*w+p*b) 0 := by
  have hm := mass_derivative ht L w s a b c
  have hv := affine_rate w b 0
  have he := ((h.first a c).add ((hv.pow 2).div_const 2)).add_const k
  refine ⟨hm,?_,?_⟩
  · apply ((hm.mul hv).add (h.stress a c)).congr_deriv
    simp only [line,zero_mul,add_zero]
    ring
  apply ((hm.mul he).add ((h.stress a c).mul hv)).congr_deriv
  simp only [line,along,zero_mul,add_zero]
  ring

/-- Energy, after elimination of mass and momentum, transports entropy.
The reduction is reversible, also at zero mass flux. -/
theorem null_iff (h : Gibbs A u τ s T C M) (ht : 0 < τ) (hT : 0 < T)
    (k L w a b c : ℝ) :
    let j := massFlux L τ w s
    NullWave A u k L τ w s a b c ↔
      b = j*a ∧ j*b = C*a + M*c ∧ (j = 0 ∨ c = 0) := by
  let j := massFlux L τ w s
  obtain ⟨hm,hp,he⟩ := flux_derivatives h ht k L w a b c
  constructor
  · rintro ⟨hm',hp',he'⟩
    have hr := hm.unique hm'
    have hb : b = j*a := sub_eq_zero.mp ((div_eq_zero_iff.mp hr).resolve_right ht.ne')
    have hj := hp.unique hp'
    rw [hr,zero_mul,zero_add] at hj
    have hmom : j*b = C*a + M*c := sub_eq_zero.mp hj
    refine ⟨hb,hmom,?_⟩
    have hq := he.unique he'
    rw [hr,zero_mul,zero_add,←hmom,hb] at hq
    have hh : j * c * T = 0 := by linear_combination hq
    exact mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hT.ne')
  rintro ⟨hb,hj,hc⟩
  have hr : (b-massFlux L τ w s*a)/τ = 0 := by rw [hb,sub_self,zero_div]
  refine ⟨hm.congr_deriv hr,hp.congr_deriv ?_,he.congr_deriv ?_⟩
  · rw [hr,zero_mul,zero_add,hj,sub_self]
  rw [hr,zero_mul,zero_add,←hj,hb]
  rcases hc with hc|hc <;> rw [hc] <;> ring

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.mass_derivative
#print axioms Kasumi.Impact.CrystalStability.flux_derivatives
#print axioms Kasumi.Impact.CrystalStability.null_iff
