import FaceTime

/-! Finite volumes with signed influx of conservative variables.
The data b are rates entering each cell, not increments. -/
noncomputable section
namespace Kasumi.OpenFV
open FaceHeat Finset PhaseDrag PhaseAffine

structure Input (C I A : Type*) where
  m : C → I → ℝ
  p : C → I → A → ℝ
  E : C → I → ℝ

variable {C F I A : Type*} [Fintype C] [Fintype F] [Fintype I] [Fintype A]

def push (v : State C I A) (b : Input C I A) (c : C) (i : I) (a : A) :=
  v.u c i a * b.p c i a - (v.u c i a)^2/2 * b.m c i

def boundary (v : State C I A) (b : Input C I A) :=
  (∑ c, ∑ i, b.E c i) - ∑ i, ∑ a, ∑ c, push v b c i a

def source (v : State C I A) (f : Flux C F I A) (b : Input C I A) :=
  drag v f + pressure v f + dissipation v f + boundary v b

theorem boundary_cells (v : State C I A) (b : Input C I A) :
    boundary v b = ∑ c, ∑ i, (b.E c i - dot (v.u c i) (b.p c i)
      + PhaseDrag.sq (v.u c) i / 2 * b.m c i) := by
  have hs : (∑ i, ∑ a, ∑ c, push v b c i a) =
      ∑ c, ∑ i, ∑ a, push v b c i a := by
    rw [sum_comm (f:=fun c i => ∑ a, push v b c i a)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [boundary,hs,←sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [push,dot,PhaseDrag.sq,sum_sub_distrib,div_eq_mul_inv,sum_mul]
  ring

structure At (q : ℝ → State C I A) (f : Flux C F I A) (b : Input C I A) (t : ℝ) : Prop where
  massPos : ∀ c i, 0 < (q t).m c i
  diffusion : ∀ e i, 0 ≤ f.diff e i
  resistance : ∀ c, Law (f.k c)
  exchange : ∀ c, Law (f.h c)
  mass : ∀ c i, HasDerivAt (fun s => (q s).m c i) (massRate f c i + b.m c i) t
  momentum : ∀ c i a, HasDerivAt (fun s => (q s).m c i * (q s).u c i a)
    (momentumRate (q t) f c i a + b.p c i a) t
  energy : ∀ c i, HasDerivAt (fun s => (q s).E c i) (energyRate (q t) f c i + b.E c i) t

section Semi
variable {q : ℝ → State C I A} {f : Flux C F I A} {b : Input C I A} {t : ℝ}

theorem mass_total (h : At q f b t) (i : I) :
    HasDerivAt (fun s => ∑ c, (q s).m c i) (∑ c, b.m c i) t := by
  simpa only [sum_add_distrib,massRate,telescope,zero_add] using
    HasDerivAt.sum (u:=univ) fun c _ => h.mass c i

theorem momentum_total (h : At q f b t) (a : A) :
    HasDerivAt (fun s => ∑ c, ∑ i, (q s).m c i * (q s).u c i a)
      (∑ c, ∑ i, b.p c i a) t := by
  have hs := momentum_balance (q t) f (fun c => (h.resistance c).1) a
  simpa only [sum_add_distrib,hs,zero_add] using HasDerivAt.sum (u:=univ) fun c _ =>
    HasDerivAt.sum (u:=univ) fun i _ => h.momentum c i a

theorem energy_total (h : At q f b t) :
    HasDerivAt (fun s => total (q s)) (∑ c, ∑ i, b.E c i) t := by
  have hs := energy_balance (q t) f (fun c => (h.resistance c).1) (fun c => (h.exchange c).1)
  simpa only [total,sum_add_distrib,hs,zero_add] using HasDerivAt.sum (u:=univ) fun c _ =>
    HasDerivAt.sum (u:=univ) fun i _ => h.energy c i

theorem kinetic_total (h : At q f b t) :
    HasDerivAt (fun s => kinetic (q s))
      (-drag (q t) f - pressure (q t) f - dissipation (q t) f +
        ∑ i, ∑ a, ∑ c, push (q t) b c i a) t := by
  have hh (c : C) (i : I) (a : A) :
      HasDerivAt (fun s => (q s).m c i*((q s).u c i a)^2/2)
        (cellKineticRate (q t) f c i a + push (q t) b c i a) t := by
    convert kinetic_scalar (u:=fun s => (q s).u c i a) (h.massPos c i)
      (h.mass c i) (h.momentum c i a) using 1
    unfold cellKineticRate push
    ring
  have hs := kinetic_balance (q t) f (fun c => (h.resistance c).1)
  simpa only [kinetic,sum_add_distrib,hs] using HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun a _ => HasDerivAt.sum (u:=univ) fun c _ => hh c i a

theorem rate (h : At q f b t) :
    HasDerivAt (fun s => internal (q s)) (source (q t) f b) t := by
  unfold internal
  convert (energy_total h).sub (kinetic_total h) using 1
  unfold source boundary
  ring
end Semi

section Fully
variable (old new : State C I A) (f : Flux C F I A) (b : Input C I A) (τ : ℝ)

def massResidual (c : C) (i : I) :=
  new.m c i - old.m c i - τ * (massRate f c i + b.m c i)
def momentumResidual (c : C) (i : I) (a : A) :=
  new.m c i * new.u c i a - old.m c i * old.u c i a -
    τ * (momentumRate new f c i a + b.p c i a)
def energyResidual (c : C) (i : I) :=
  new.E c i - old.E c i - τ * (energyRate new f c i + b.E c i)

structure Exact : Prop where
  mass : ∀ c i, massResidual old new f b τ c i = 0
  momentum : ∀ c i a, momentumResidual old new f b τ c i a = 0
  energy : ∀ c i, energyResidual old new f b τ c i = 0

def residualWork :=
  ∑ c, ∑ i, (energyResidual old new f b τ c i -
    dot (new.u c i) (momentumResidual old new f b τ c i) +
    PhaseDrag.sq (new.u c) i / 2 * massResidual old new f b τ c i)

theorem work_split :
    FaceTime.residualWork old new f τ = residualWork old new f b τ + τ * boundary new b := by
  rw [FaceTime.work_cells,boundary_cells,residualWork]
  simp only [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
  have hp : dot (new.u c i) (FaceTime.momentumResidual old new f τ c i) =
      dot (new.u c i) (momentumResidual old new f b τ c i) + τ*dot (new.u c i) (b.p c i) := by
    simp only [dot,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold momentumResidual FaceTime.momentumResidual
    ring
  rw [hp]
  unfold FaceTime.energyResidual FaceTime.massResidual energyResidual massResidual
  ring

theorem step (hk : ∀ c, Symm (f.k c)) (hh : ∀ c, Symm (f.h c)) :
    internal new - internal old =
      τ*source new f b + FaceTime.timeLoss old new + residualWork old new f b τ := by
  rw [FaceTime.step old new f τ hk hh,work_split old new f b τ,source]
  ring

variable {old new f b τ}

theorem vanishes (h : Exact old new f b τ) : residualWork old new f b τ = 0 := by
  simp [residualWork,dot,h.energy,h.mass,h.momentum]

theorem resolved (h : Exact old new f b τ) (hk : ∀ c, Symm (f.k c))
    (hh : ∀ c, Symm (f.h c)) :
    internal new - internal old = τ*source new f b + FaceTime.timeLoss old new := by
  rw [step old new f b τ hk hh,vanishes h,add_zero]
end Fully

/-- Contribution of one signed port to the derivative of internal energy
in the receiving cell. Its velocity is v, not necessarily the face velocity. -/
def port (v : A → ℝ) (m : ℝ) (p : A → ℝ) (e : ℝ) :=
  e - dot v p + (∑ a, v a ^ 2) / 2 * m

theorem ports (v : State C I A) (b : Input C I A) :
    boundary v b = ∑ c, ∑ i, port (v.u c i) (b.m c i) (b.p c i) (b.E c i) :=
  boundary_cells v b

/-- If the incoming Euler flux is evaluated at w, separate its actual
internal advection r from traction work and the slip square. The sign
of the square depends on the signed mass flux. -/
theorem port_split (v w π : A → ℝ) (m r : ℝ) :
    port v m (fun a => m*w a + π a) (r + dot w π + (∑ a, w a ^ 2) / 2 * m) =
      r + dot (w-v) π + (∑ a, (w a - v a)^2) / 2 * m := by
  have eq : dot w π + (∑ a, w a ^ 2) / 2 * m - dot v (fun a => m*w a + π a) +
      (∑ a, v a ^ 2) / 2 * m = dot (w-v) π + (∑ a, (w a - v a)^2) / 2 * m := by
    simp only [dot,Pi.sub_apply,div_eq_mul_inv,sum_mul,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  unfold port
  linarith only [eq]

theorem matched (v π : A → ℝ) (m r : ℝ) :
    port v m (fun a => m*v a + π a) (r + dot v π + (∑ a, v a ^ 2) / 2 * m) = r := by
  rw [port_split]
  simp [dot]

theorem port_boost (v p d : A → ℝ) (m e : ℝ) :
    port (v+d) m (fun a => p a + m*d a) (e + dot d p + (∑ a, d a ^ 2) / 2 * m) =
    port v m p e := by
  have eq : dot d p + (∑ a, d a ^ 2) / 2 * m - dot (v+d) (fun a => p a + m*d a) +
      (∑ a, (v+d) a ^ 2) / 2 * m = (∑ a, v a ^ 2) / 2 * m - dot v p := by
    simp only [dot,Pi.add_apply,div_eq_mul_inv,sum_mul,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  unfold port
  linarith only [eq]

def transform (b : Input C I A) (d : A → ℝ) : Input C I A where
  m := b.m
  p c i a := b.p c i a + b.m c i*d a
  E c i := b.E c i + dot d (b.p c i) + (∑ a, d a ^ 2) / 2 * b.m c i

theorem boost (v : State C I A) (f : Flux C F I A) (b : Input C I A) (d : A → ℝ) :
    let w := {v with u := fun c i a => v.u c i a + d a}
    boundary w (transform b d) = boundary v b ∧ source w f (transform b d) = source v f b := by
  intro w
  have he : boundary w (transform b d) = boundary v b := by
    rw [ports,ports]
    exact sum_congr rfl fun c _ => sum_congr rfl fun i _ =>
      port_boost (v.u c i) (b.p c i) d (b.m c i) (b.E c i)
  obtain ⟨h1,h2,h3⟩ := FaceHeat.boost v f d
  refine ⟨he,?_⟩
  rw [source,source,he]
  unfold w
  rw [h1,h2,h3]

end Kasumi.OpenFV
#print axioms Kasumi.OpenFV.boundary_cells
#print axioms Kasumi.OpenFV.mass_total
#print axioms Kasumi.OpenFV.momentum_total
#print axioms Kasumi.OpenFV.energy_total
#print axioms Kasumi.OpenFV.kinetic_total
#print axioms Kasumi.OpenFV.rate
#print axioms Kasumi.OpenFV.work_split
#print axioms Kasumi.OpenFV.step
#print axioms Kasumi.OpenFV.vanishes
#print axioms Kasumi.OpenFV.resolved
#print axioms Kasumi.OpenFV.ports
#print axioms Kasumi.OpenFV.port_split
#print axioms Kasumi.OpenFV.matched
#print axioms Kasumi.OpenFV.port_boost
#print axioms Kasumi.OpenFV.boost
