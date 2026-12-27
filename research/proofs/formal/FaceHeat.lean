import PhaseODE

/-! A conservative method of lines on a closed mesh. Each face occurs once
with an orientation. Fluxes and the phase coefficients are evaluated at
the instant under consideration. Only conservative variables are
differentiated. No smoothness of a velocity field in space is used. -/
noncomputable section
namespace Kasumi.FaceHeat
open Finset PhaseAffine PhaseDrag

structure State (C I A : Type*) where
  m : C → I → ℝ
  u : C → I → A → ℝ
  E : C → I → ℝ
  T : C → I → ℝ

structure Flux (C F I A : Type*) where
  left : F → C
  right : F → C
  mass : F → I → ℝ
  energy : F → I → ℝ
  diff : F → I → ℝ
  pressure : F → I → A → ℝ
  k : C → I → I → ℝ
  h : C → I → I → ℝ

variable {C F I A : Type*} [Fintype C] [Fintype F] [Fintype I] [Fintype A]

def net (f : Flux C F I A) (x : F → ℝ) (c : C) :=
  open Classical in
  ∑ e, ((if c = f.right e then x e else 0) - (if c = f.left e then x e else 0))

def momentumFlux (v : State C I A) (f : Flux C F I A) (e : F) (i : I) (a : A) :=
  let l := v.u (f.left e) i a
  let r := v.u (f.right e) i a
  f.mass e i * (l+r)/2 + f.pressure e i a + f.diff e i * (l-r)

def massRate (f : Flux C F I A) (c : C) (i : I) :=
  net f (fun e => f.mass e i) c

def momentumRate (v : State C I A) (f : Flux C F I A) (c : C) (i : I) (a : A) :=
  net f (fun e => momentumFlux v f e i a) c - force (v.u c) (f.k c) i a

def energyRate (v : State C I A) (f : Flux C F I A) (c : C) (i : I) :=
  net f (fun e => f.energy e i) c +
  (heat (v.u c) (f.k c) i - dot (v.u c i) (force (v.u c) (f.k c) i) -
    lap (f.h c) (v.T c) i)

structure At (q : ℝ → State C I A) (f : Flux C F I A) (t : ℝ) : Prop where
  massPos : ∀ c i, 0 < (q t).m c i
  diffusion : ∀ e i, 0 ≤ f.diff e i
  resistance : ∀ c, Law (f.k c)
  exchange : ∀ c, Law (f.h c)
  mass : ∀ c i, HasDerivAt (fun s => (q s).m c i) (massRate f c i) t
  momentum : ∀ c i a, HasDerivAt (fun s => (q s).m c i * (q s).u c i a)
    (momentumRate (q t) f c i a) t
  energy : ∀ c i, HasDerivAt (fun s => (q s).E c i) (energyRate (q t) f c i) t

def total (v : State C I A) := ∑ c, ∑ i, v.E c i
def kinetic (v : State C I A) := ∑ i, ∑ a, ∑ c, v.m c i * (v.u c i a)^2 / 2
def internal (v : State C I A) := total v - kinetic v
def drag (v : State C I A) (f : Flux C F I A) :=
  ∑ c, ∑ i, heat (v.u c) (f.k c) i
def jump (v : State C I A) (f : Flux C F I A) (e : F) (i : I) (a : A) :=
  v.u (f.left e) i a - v.u (f.right e) i a
def pressure (v : State C I A) (f : Flux C F I A) :=
  ∑ i, ∑ a, ∑ e, jump v f e i a * f.pressure e i a
def dissipation (v : State C I A) (f : Flux C F I A) :=
  ∑ i, ∑ a, ∑ e, f.diff e i * (jump v f e i a)^2

variable {q : ℝ → State C I A} {f : Flux C F I A} {t : ℝ}

theorem unpack (v : State C I A) :
    internal v = ∑ c, ∑ i, (v.E c i - v.m c i * PhaseDrag.sq (v.u c) i / 2) := by
  rw [internal,total,kinetic]
  simp only [sum_sub_distrib,PhaseDrag.sq,mul_sum,div_eq_mul_inv,sum_mul]
  congr 1
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun c i => ∑ a, v.m c i * (v.u c i a)^2 * (2:ℝ)⁻¹)]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype I] [Fintype A] in
theorem by_parts (f : Flux C F I A) (x : F → ℝ) (w : C → ℝ) :
    (∑ c, w c * net f x c) = ∑ e, (w (f.right e)-w (f.left e))*x e := by
  classical
  simp only [net,mul_sum]
  rw [sum_comm]
  simp [mul_sub,sum_sub_distrib,sub_mul]

omit [Fintype I] [Fintype A] in
theorem telescope (f : Flux C F I A) (x : F → ℝ) : ∑ c, net f x c = 0 := by
  simpa using by_parts f x (fun _ => 1)

theorem energy_balance (v : State C I A) (f : Flux C F I A)
    (hk : ∀ c, Symm (f.k c)) (hh : ∀ c, Symm (f.h c)) :
    (∑ c, ∑ i, energyRate v f c i) = 0 := by
  simp only [energyRate,sum_add_distrib,sum_sub_distrib,
    PhaseDrag.work _ (hk _),sub_self,balanced_force (hh _),add_zero]
  rw [sum_comm]
  simp only [telescope,sum_const_zero]

theorem energy_total (h : At q f t) : HasDerivAt (fun s => total (q s)) 0 t := by
  have hs := energy_balance (q t) f (fun c => (h.resistance c).1) (fun c => (h.exchange c).1)
  simpa only [total,hs] using HasDerivAt.sum (u:=univ) fun c _ =>
    HasDerivAt.sum (u:=univ) fun i _ => h.energy c i

theorem mass_total (h : At q f t) (i : I) :
    HasDerivAt (fun s => ∑ c, (q s).m c i) 0 t := by
  simpa only [massRate,telescope] using HasDerivAt.sum (u:=univ) fun c _ => h.mass c i

omit [Fintype A] in
theorem momentum_balance (v : State C I A) (f : Flux C F I A)
    (hk : ∀ c, Symm (f.k c)) (a : A) :
    (∑ c, ∑ i, momentumRate v f c i a) = 0 := by
  simp only [momentumRate,sum_sub_distrib,force,balanced_force (hk _),sub_zero]
  rw [sum_comm]
  simp only [telescope,sum_const_zero]

theorem momentum_total (h : At q f t) (a : A) :
    HasDerivAt (fun s => ∑ c, ∑ i, (q s).m c i * (q s).u c i a) 0 t := by
  have hs := momentum_balance (q t) f (fun c => (h.resistance c).1) a
  simpa only [hs] using HasDerivAt.sum (u:=univ) fun c _ =>
    HasDerivAt.sum (u:=univ) fun i _ => h.momentum c i a

/-- The derivative of kinetic energy uses only the two conservative
derivatives. No separate velocity equation is assumed. -/
theorem kinetic_scalar {m u : ℝ → ℝ} {dm dp : ℝ} (hp : 0 < m t)
    (hm : HasDerivAt m dm t) (hu : HasDerivAt (fun s => m s*u s) dp t) :
    HasDerivAt (fun s => m s * u s ^ 2 / 2) (u t*dp - u t^2/2*dm) t := by
  have h := ((hu.pow 2).div hm hp.ne').div_const 2
  have he : (fun s => m s * u s ^ 2 / 2) = fun s => (m s*u s)^2/m s/2 := by
    funext s
    by_cases hx : m s = 0
    · simp [hx]
    field_simp
    ring
  rw [he]
  convert h using 1
  norm_num
  field_simp
  ring

def cellKineticRate (v : State C I A) (f : Flux C F I A) (c : C) (i : I) (a : A) :=
  v.u c i a * momentumRate v f c i a - (v.u c i a)^2/2 * massRate f c i

omit [Fintype A] in
theorem face_identity (v : State C I A) (f : Flux C F I A) (i : I) (a : A) :
    (∑ c, cellKineticRate v f c i a) =
      -(∑ c, v.u c i a * force (v.u c) (f.k c) i a) -
      (∑ e, jump v f e i a * f.pressure e i a) -
      (∑ e, f.diff e i * (jump v f e i a)^2) := by
  simp only [cellKineticRate,momentumRate,massRate,mul_sub,sum_sub_distrib]
  rw [by_parts f _ (fun c => v.u c i a),by_parts f _ (fun c => (v.u c i a)^2/2)]
  suffices h :
      (∑ e, (v.u (f.right e) i a-v.u (f.left e) i a)*momentumFlux v f e i a) -
        (∑ e, ((v.u (f.right e) i a)^2/2-(v.u (f.left e) i a)^2/2)*f.mass e i) =
      -(∑ e, jump v f e i a * f.pressure e i a) -
        (∑ e, f.diff e i * (jump v f e i a)^2) by linarith only [h]
  rw [←sum_sub_distrib,←sum_neg_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold jump momentumFlux
  ring

theorem kinetic_balance (v : State C I A) (f : Flux C F I A)
    (hk : ∀ c, Symm (f.k c)) :
    (∑ i, ∑ a, ∑ c, cellKineticRate v f c i a) =
      -drag v f - pressure v f - dissipation v f := by
  have hu : (∑ i, ∑ a, ∑ c, v.u c i a * force (v.u c) (f.k c) i a) = drag v f := by
    simp only [drag,PhaseDrag.work _ (hk _),dot]
    rw [sum_comm (f:=fun c i => ∑ a, v.u c i a * force (v.u c) (f.k c) i a)]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [face_identity,sum_sub_distrib,sum_neg_distrib,hu,pressure,dissipation]

theorem kinetic_total (h : At q f t) :
    HasDerivAt (fun s => kinetic (q s))
      (-drag (q t) f - pressure (q t) f - dissipation (q t) f) t := by
  have hh (c : C) (i : I) (a : A) :
      HasDerivAt (fun s => (q s).m c i*((q s).u c i a)^2/2)
        (cellKineticRate (q t) f c i a) t :=
    kinetic_scalar (u:=fun s => (q s).u c i a) (h.massPos c i) (h.mass c i) (h.momentum c i a)
  have hs := kinetic_balance (q t) f (fun c => (h.resistance c).1)
  simpa only [kinetic,hs] using HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun a _ => HasDerivAt.sum (u:=univ) fun c _ => hh c i a

theorem rate (h : At q f t) :
    HasDerivAt (fun s => internal (q s))
      (drag (q t) f + pressure (q t) f + dissipation (q t) f) t := by
  unfold internal
  convert (energy_total h).sub (kinetic_total h) using 1
  ring

theorem signs (h : At q f t) :
    0 ≤ drag (q t) f ∧ 0 ≤ dissipation (q t) f := by
  exact ⟨sum_nonneg fun c _ => sum_nonneg fun i _ =>
    PhaseDrag.nonnegative _ (h.resistance c) i,
    sum_nonneg fun i _ => sum_nonneg fun _ _ => sum_nonneg fun e _ =>
      mul_nonneg (h.diffusion e i) (sq_nonneg _)⟩

omit [Fintype C] in
/-- At contacts, a normal mass flux does not imply frictionless numerical
transport of tangential shear. Every damped face must have zero velocity
jump for the term to vanish. -/
theorem zero_iff (v : State C I A) (f : Flux C F I A) (hd : ∀ e i, 0 ≤ f.diff e i) :
    dissipation v f = 0 ↔
      ∀ e i, 0 < f.diff e i → v.u (f.left e) i = v.u (f.right e) i := by
  have hn (e : F) (i : I) (a : A) := mul_nonneg (hd e i) (sq_nonneg (jump v f e i a))
  rw [dissipation, sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg fun a _ => sum_nonneg fun e _ => hn e i a)]
  constructor
  · intro h e i hp
    funext a
    have ha := (sum_eq_zero_iff_of_nonneg
      (fun a _ => sum_nonneg fun e _ => hn e i a)).mp (h i (mem_univ i)) a (mem_univ a)
    have he := (sum_eq_zero_iff_of_nonneg
      (fun e _ => hn e i a)).mp ha e (mem_univ e)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hp.ne'))
  intro h i _
  refine sum_eq_zero fun a _ => sum_eq_zero fun e _ => ?_
  rcases (hd e i).eq_or_lt with ha | ha
  · rw [←ha,zero_mul]
  simp [jump,h e i ha]

/-- Galilean invariance of the instantaneous power channels for a fixed
pressure traction and coefficients. The mass and total fluxes disappear
from the global formula. -/
theorem boost (v : State C I A) (f : Flux C F I A) (b : A → ℝ) :
    let w := {v with u := fun c i a => v.u c i a + b a}
    drag w f = drag v f ∧ pressure w f = pressure v f ∧ dissipation w f = dissipation v f := by
  intro w
  have hd (c : C) : heat (w.u c) (f.k c) = heat (v.u c) (f.k c) :=
    (PhaseDrag.translate (v.u c) b (f.k c)).2
  have hj (e : F) (i : I) (a : A) : jump w f e i a = jump v f e i a := by
    simp only [jump,w,add_sub_add_right_eq_sub]
  simp only [drag,hd,pressure,dissipation,hj,and_self]

end Kasumi.FaceHeat
#print axioms Kasumi.FaceHeat.unpack
#print axioms Kasumi.FaceHeat.by_parts
#print axioms Kasumi.FaceHeat.telescope
#print axioms Kasumi.FaceHeat.energy_balance
#print axioms Kasumi.FaceHeat.energy_total
#print axioms Kasumi.FaceHeat.mass_total
#print axioms Kasumi.FaceHeat.momentum_balance
#print axioms Kasumi.FaceHeat.momentum_total
#print axioms Kasumi.FaceHeat.kinetic_scalar
#print axioms Kasumi.FaceHeat.face_identity
#print axioms Kasumi.FaceHeat.kinetic_balance
#print axioms Kasumi.FaceHeat.kinetic_total
#print axioms Kasumi.FaceHeat.rate
#print axioms Kasumi.FaceHeat.signs
#print axioms Kasumi.FaceHeat.zero_iff
#print axioms Kasumi.FaceHeat.boost
