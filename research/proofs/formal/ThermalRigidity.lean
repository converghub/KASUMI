import ThermalFlow
import ThermalOperator

/-! Recover the evolution from the full Euler equations. No assumption on
the spatial dependence of pressure. On the whole line a positive pressure
cannot sustain a nonzero constant gradient. -/
noncomputable section
namespace Kasumi.Thermal
open PhaseAffine PhaseDrag EulerRay Finset
open Continuum (X D Slot axis coord last3)
open StiffPhase (EOS)
attribute [local simp] last3

theorem flat {f : ℝ → ℝ} {d : ℝ} (hp : ∀ a, 0 < f a)
    (h : ∀ a, HasDerivAt f d a) : d = 0 := by
  have hc (a : ℝ) : HasDerivAt (fun s => f s - d*s) 0 a := by
    simpa using (h a).sub ((hasDerivAt_id' a).const_mul d)
  have hf (a : ℝ) : f a - d*a = f 0 := by
    rcases le_total (0:ℝ) a with ha|ha
    · simpa using PhaseODE.constant_ends ha (fun s _ => hc s)
    · simpa using (PhaseODE.constant_ends ha (fun s _ => hc s)).symm
  by_contra hn
  have ha := hf (-f 0 / d)
  rw [mul_div_cancel₀ _ hn] at ha
  linarith [hp (-f 0 / d)]

variable {P : Type*}
structure Layout (b : ℝ) (z : ℝ → P → ℝ) (u : Fluid P) : Prop where
  density : ∀ t x i, (u t x i).ρ = 1
  velocity : ∀ t x i, (u t x i).v = ![baseFlow b x, z t i, 0]

theorem layout (g : P → EOS) (b : ℝ) (z : ℝ → P → ℝ) : Layout b z (flow g b z) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

variable [Fintype P] {u : Fluid P} {g : P → EOS} {k : P → P → ℝ} {b : ℝ} {z w : ℝ → P → ℝ}

def PDE (g : P → EOS) (k : P → P → ℝ) (u : Fluid P) :=
  ∀ t, 0 ≤ t → ∀ x, ∃ r, Local g k u t x r

def Evolves (k : P → P → ℝ) (z : ℝ → P → ℝ) :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => z s i) (-lap k (z t) i) t

theorem components (hl : Layout b z u) {t : ℝ} {x : X} {r : Slot → P → Rates D}
    (h : Local g k u t x r) (i : P) :
    HasDerivAt (fun s => z s i) ((r none i).dp 1) t ∧
    HasDerivAt (fun a => (u t (Function.update x 1 a) i).p)
      (-lap k (z t) i - (r none i).dp 1) (x 1) := by
  have mt := (h.lines none i).mom_eq 1
  have mx := (h.lines (some 0) i).mom_eq 1
  have my := (h.lines (some 1) i).mom_eq 1
  have mz := (h.lines (some 2) i).mom_eq 1
  simp [trace,coord,mass,mom,axis,time,NormalTrace.j,NormalTrace.u,hl.density,
    hl.velocity,Fin.sum_univ_three,baseFlow,FrontHeat.p] at mt mx my mz
  have hx := mx.unique (hasDerivAt_const _ _)
  have hz := mz.unique (hasDerivAt_const _ _)
  have he := h.pde.mom_eq i 1
  simp [Fintype.sum_option,Fin.sum_univ_three,hx,hz,force,vel,hl.velocity] at he
  refine ⟨mt,?_⟩
  rw [show -lap k (z t) i - (r none i).dp 1 = (r (some 1) i).dp 1 by linarith]
  simpa using my

theorem forced (h : PDE g k u) (hl : Layout b z u) : Evolves k z := by
  intro t ht i
  obtain ⟨r,hr⟩ := h t ht 0
  have hd := (components hl hr i).1
  let f := fun a : ℝ => (u t (Function.update 0 1 a) i).p
  have hf (a : ℝ) : HasDerivAt f (-lap k (z t) i - (r none i).dp 1) a := by
    obtain ⟨s,hs⟩ := h t ht (Function.update 0 1 a)
    obtain ⟨h1,h2⟩ := components hl hs i
    simpa [h1.unique hd,f] using h2
  have he := flat (fun a => (u t (Function.update 0 1 a) i).pressure) hf
  rwa [sub_eq_zero.mp he]

theorem unique (hk : Law k) (hz : Evolves k z) (hw : Evolves k w) (h : z 0 = w 0)
    {t : ℝ} (ht : 0 ≤ t) : z t = w t := by
  obtain ⟨l,e,_,he,hp⟩ := Operator.eigensystem hk (fun _ => 1)
  have hg (a : P → ℝ) : Operator.conjugate k (fun _ => 1) a = lap k a := by
    funext i
    simp [Operator.conjugate,Operator.scale,lap]
  have hm (x : ℝ → P → ℝ) (hx : Evolves k x) (i) :
      dot (e i) (x t) = dot (e i) (x 0) * Real.exp (-l i*t) :=
    Operator.mode hk.1 (he i) (fun s hs j => by rw [hg]; exact hx s hs j) ht
  have hs (i) : dot (e i) (fun j => z t j - w t j) = 0 := by
    rw [show dot (e i) (fun j => z t j - w t j) = dot (e i) (z t) - dot (e i) (w t) by
      simp [dot,mul_sub,sum_sub_distrib],hm z hz,hm w hw,h,sub_self]
  have hv := hp (fun j => z t j - w t j)
  simp only [hs,zero_pow (by decide : 2 ≠ 0),sum_const_zero] at hv
  funext i
  have hi := single_le_sum (f:=fun j => (z t j - w t j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq hv.symm) (sq_nonneg _)))

def cumulative (k : P → P → ℝ) (u : Fluid P) (x : X) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, friction (u s x) k

def transverse (y : P → ℝ) := (∑ i, y i^2)/2

theorem drops (hk : Law k) (hl : Layout b z u) (hz : Evolves k z) (x : X)
    {t : ℝ} (ht : 0 ≤ t) :
    cumulative k u x t = transverse (z 0) - transverse (z t) := by
  let v := fun s => vel (u s x)
  have hv : Operator.Flow k v := by
    intro s hs i a
    fin_cases a <;> simp [v,force,vel,hl.velocity,lap] <;>
      first | exact hasDerivAt_const _ _ | exact hz s hs i
  have hq (s) : Operator.kinetic (v s) = (∑ _i : P, baseFlow b x ^ 2/2) + transverse (z s) := by
    simp [Operator.kinetic,PhaseDrag.sq,v,vel,hl.velocity,Fin.sum_univ_three,add_div,
      sum_add_distrib,transverse,sum_div]
  change (∫ s in (0:ℝ)..t, ∑ i, heat (v s) k i) = _
  rw [Operator.integrated hk hv ht,hq,hq]
  ring

end Kasumi.Thermal
#print axioms Kasumi.Thermal.flat
#print axioms Kasumi.Thermal.layout
#print axioms Kasumi.Thermal.components
#print axioms Kasumi.Thermal.forced
#print axioms Kasumi.Thermal.unique
#print axioms Kasumi.Thermal.drops
