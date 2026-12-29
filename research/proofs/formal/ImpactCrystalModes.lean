import ImpactCrystalAcoustic

/-! All infinitesimal input data decompose into two longitudinal waves,
two transverse vector waves and a stationary entropy wave. The amplitudes
remain unique even when the longitudinal and shear speeds coincide,
because the polarizations are specified separately. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

structure Resolution (ν : Vec) (p q : ℝ) (a b : Vec) (x y : ℝ) (r s : Vec) : Prop where
  first : dot ν r = 0
  second : dot ν s = 0
  position : ∀ i, a i = (x+y)*ν i + r i + s i
  velocity : ∀ i, b i = p*(x-y)*ν i + q*(r i-s i)

variable {ν : Vec} {p q : ℝ} {a b : Vec}

theorem resolve_line (hn : dot ν ν = 1) (hp : 0 < p) (hq : 0 < q) (a b : Vec) :
    ∃ x y r s, Resolution ν p q a b x y r s := by
  let x := (dot ν a + dot ν b / p)/2
  let y := (dot ν a - dot ν b / p)/2
  let r : Vec := fun i => (tangent ν a i + tangent ν b i / q)/2
  let s : Vec := fun i => (tangent ν a i - tangent ν b i / q)/2
  have hx : x+y = dot ν a := by unfold x y; ring
  have hy : p*(x-y) = dot ν b := by unfold x y; field_simp; ring
  have hr (i : Axis) : r i+s i = tangent ν a i := by unfold r s; ring
  have hs (i : Axis) : q*(r i-s i) = tangent ν b i := by unfold r s; field_simp; ring
  have ha := tangent_dot hn a
  have hb := tangent_dot hn b
  unfold dot at ha hb
  refine ⟨x,y,r,s,?_,?_,fun i => ?_,fun i => ?_⟩
  · simp only [r,dot,mul_div_assoc',mul_add,←sum_div,sum_add_distrib,ha,hb,zero_div,add_zero]
  · simp only [s,dot,mul_div_assoc',mul_sub,←sum_div,sum_sub_distrib,ha,hb,zero_div,sub_zero]
  · rw [hx,add_assoc,hr,tangent]
    ring
  rw [hy,hs,tangent]
  ring

theorem resolve_projection (hn : dot ν ν = 1) {x y : ℝ} {r s : Vec}
    (h : Resolution ν p q a b x y r s) :
    dot ν a = x+y ∧ dot ν b = p*(x-y) := by
  have e (i : Axis) : ν i*a i = (x+y)*(ν i*ν i) + ν i*r i + ν i*s i := by
    rw [h.position]
    ring
  have f (i : Axis) : ν i*b i = p*(x-y)*(ν i*ν i) + q*(ν i*r i - ν i*s i) := by
    rw [h.velocity]
    ring
  have hr := h.first
  have hs := h.second
  unfold dot at hn hr hs
  simp only [dot,e,f,sum_add_distrib,←mul_sum,sum_sub_distrib,hn,hr,hs]
  simp

theorem resolve_unique (hn : dot ν ν = 1) (hp : 0 < p) (hq : 0 < q)
    {x y x' y' : ℝ} {r s r' s' : Vec} (h : Resolution ν p q a b x y r s)
    (h' : Resolution ν p q a b x' y' r' s') :
    x = x' ∧ y = y' ∧ r = r' ∧ s = s' := by
  have h₁ := (resolve_projection hn h).1.symm.trans (resolve_projection hn h').1
  have h₂ := mul_left_cancel₀ hp.ne'
    ((resolve_projection hn h).2.symm.trans (resolve_projection hn h').2)
  have hx : x = x' := by linarith only [h₁,h₂]
  have hy : y = y' := by linarith only [h₁,h₂]
  subst x' y'
  have e (i : Axis) : r i - s i = r' i - s' i :=
    mul_left_cancel₀ hq.ne' (add_left_cancel ((h.velocity i).symm.trans (h'.velocity i)))
  refine ⟨rfl,rfl,funext fun i => ?_,funext fun i => ?_⟩ <;>
    linarith only [e i,h.position i,h'.position i]

variable {A : Crystal} {u : Caloric} {δ s T : ℝ}

theorem pressure_mode (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T (p^2) 0)
    (ht : 0 < T) (v : Vec) {L : ℝ} (hL : L^2 = p^2) (x : ℝ) :
    PlaneKernel A ν u L (offset ν δ) v s (fun i => x*ν i) (fun i => -L*(x*ν i)) 0 := by
  have he : dot ν (fun i => x*ν i) = x := by
    simp only [dot,mul_left_comm (ν _) x,←mul_sum]
    rw [show (∑ i, ν i*ν i) = 1 from hn,mul_one]
  refine (kernel_iff hn hg ht _ _ _ _ _).mpr ⟨fun _ => rfl,fun i => ?_,Or.inr rfl⟩
  rw [acoustic,tangent,he,hL]
  ring

theorem shear_mode (hn : dot ν ν = 1) {C : ℝ} (hg : Gibbs A u (1-δ) s T C 0)
    (ht : 0 < T) (v : Vec) {L : ℝ} (hL : L^2 = A.μ) {r : Vec} (hr : dot ν r = 0) :
    PlaneKernel A ν u L (offset ν δ) v s r (fun i => -L*r i) 0 := by
  refine (kernel_iff hn hg ht _ _ _ _ _).mpr ⟨fun _ => rfl,fun i => ?_,Or.inr rfl⟩
  rw [acoustic,tangent,hr,hL]
  ring

theorem complete_modes (hn : dot ν ν = 1) (A : Crystal) {d : ℝ} (hd : 0 < d)
    (z : ℝ) (hδ : δ = 0 ∨ δ = d) (v a b : Vec) (c : ℝ) :
    let P := sound A δ
    let S := shearSpeed A
    let K := fun L => PlaneKernel A ν (modified A d z) L (offset ν δ) v (entropyAt A d z δ)
    ∃ x y r t, Resolution ν P S a b x y r t ∧
      K 0 0 0 c ∧
      K (-P) (fun i => x*ν i) (fun i => -(-P)*(x*ν i)) 0 ∧
      K P (fun i => y*ν i) (fun i => -P*(y*ν i)) 0 ∧
      K (-S) r (fun i => -(-S)*r i) 0 ∧ K S t (fun i => -S*t i) 0 ∧
      ∀ x' y' r' t', Resolution ν P S a b x' y' r' t' →
        x = x' ∧ y = y' ∧ r = r' ∧ t = t' := by
  have hg := trace_gibbs A hd z hδ
  have ht := temperature_pos A δ
  have hp := sound_pos A δ
  have hq := shear_speed_pos A
  obtain ⟨x,y,r,t,h⟩ := resolve_line hn hp hq a b
  refine ⟨x,y,r,t,h,(kernel_iff hn hg ht _ _ _ _ _).mpr ?_,
    pressure_mode hn hg ht v (neg_sq _) x,pressure_mode hn hg ht v rfl y,
    shear_mode hn hg ht v ((neg_sq _).trans (shear_speed_sq A)) h.first,
    shear_mode hn hg ht v (shear_speed_sq A) h.second,fun _ _ _ _ => resolve_unique hn hp hq h⟩
  simp [acoustic,tangent,dot]

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.resolve_line
#print axioms Kasumi.Impact.CrystalStability.resolve_projection
#print axioms Kasumi.Impact.CrystalStability.resolve_unique
#print axioms Kasumi.Impact.CrystalStability.pressure_mode
#print axioms Kasumi.Impact.CrystalStability.shear_mode
#print axioms Kasumi.Impact.CrystalStability.complete_modes
