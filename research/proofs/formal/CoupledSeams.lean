import CoupledCharts
import CoupledContact
import FrontHeat

/-! Internal seams use the actual traces of each chart. A phase can pass
unchanged, cross a stiffened-gas front, or meet a material surface.
Different laws can apply at different points up to a surface null set. -/
noncomputable section
namespace Kasumi.Coupled.Seam
open Chart MeasureTheory Finset PhaseAffine
open StiffPhase (EOS)

def relative (b : Body) (x : X) (ν : Vec) (D : ℝ) :=
  (dot ν (b.v x) - D) * (b.ρ x * b.e x) + dot ν (b.q x)

def state (b : Body) (x : X) : Contact.Trace :=
  ⟨b.ρ x,b.v x,b.e x + b.W (b.F x),stress b x,b.q x⟩

structure Gas (g : EOS) (b : Body) (x : X) (a : NormalTrace.State Axis) : Prop where
  fluid : b.solid = false
  density : b.ρ x = a.ρ
  velocity : b.v x = a.v
  pressure : b.p x = FrontHeat.p g a
  energy : b.ρ x * b.e x = FrontHeat.U g a
  unloaded : b.W (b.F x) = 0
  inviscid : ∀ i j, stress b x i j = if i = j then -b.p x else 0
  adiabatic : b.q x = 0

inductive Joint (l r : Body) (x : X) (ν : Vec) (D : ℝ) : ℝ → ℝ → ℝ → Prop
  | pass (h : state l x = state r x) (e : l.e x = r.e x) : Joint l r x ν D 0 0 0
  | front {g : EOS} {a b : NormalTrace.State Axis}
      (left : Gas g l x a) (right : Gas g r x b) (law : FrontHeat.Oriented g ν D a b) :
      Joint l r x ν D (FrontHeat.revBoth g ν D a b) (FrontHeat.shockBoth g ν D a b) 0
  | surface {f : Contact.Face} (left : state l x = f.L) (right : state r x = f.R)
      (hn : ν = f.n) (hw : D = dot f.n f.w) (law : Contact.Law f) :
      Joint l r x ν D 0 0 (Contact.slip f)

theorem gas_flux {g : EOS} {b : Body} {x : X} {a : NormalTrace.State Axis}
    (h : Gas g b x a) (ν : Vec) (D : ℝ) :
    relative b x ν D = FrontHeat.flux g ν D a := by
  simp [relative,h.velocity,h.energy,h.adiabatic,dot,FrontHeat.flux,NormalTrace.u]

theorem joint_rate {l r : Body} {x : X} {ν : Vec} {D c s j : ℝ}
    (h : Joint l r x ν D c s j) :
    relative r x ν D - relative l x ν D = c + s + j ∧ 0 ≤ s ∧ 0 ≤ j := by
  cases h with
  | pass h e =>
    have v : l.v x = r.v x := congrArg Contact.Trace.v h
    have q : l.q x = r.q x := congrArg Contact.Trace.q h
    have a : l.ρ x = r.ρ x := congrArg Contact.Trace.ρ h
    simp [relative,v,q,a,e]
  | front left right law =>
    rw [gas_flux left,gas_flux right,add_zero]
    exact ⟨(FrontHeat.splitBoth law).1,(FrontHeat.splitBoth law).2,le_rfl⟩
  | @surface f left right hn hw law =>
    have vl : l.v x = f.L.v := congrArg Contact.Trace.v left
    have vr : r.v x = f.R.v := congrArg Contact.Trace.v right
    have ql : l.q x = f.L.q := congrArg Contact.Trace.q left
    have qr : r.q x = f.R.q := congrArg Contact.Trace.q right
    simp only [relative,hn,hw,vl,vr,ql,qr,law.left,law.right,sub_self,zero_mul,zero_add]
    exact ⟨(Contact.balance law).1,le_rfl,(Contact.balance law).2⟩

variable {I : Type*} [Fintype I]

theorem normal_rate (m : Mixture I) (x : X) (ν : Vec) (D a : ℝ) :
    (∑ j : Axis, a * ν j * current m j.succ x) - a * D * current m 0 x =
      a * ∑ i, relative (m.phase i) x ν D := by
  simp only [current,mul_sum,←sum_sub_distrib]
  rw [sum_comm]
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [thermal,mass,Fin.cases_succ,Fin.cases_zero,add_zero,mul_one,relative,dot,
    mul_add,sum_add_distrib,sub_mul,sum_mul,mul_sum]
  simp only [Fin.sum_univ_three]
  ring

def point (B : Box) (t : X) (y : Vec) : X := (dir B).insertNth (t (dir B)) y
def cap (B : Box) (T : Tile I) (t : X) := edge (field B T) (dir B) t
structure Matches (B : Box) (T : Tile I) (t : X) (y : Vec)
    (x : X) (ν : Vec) (D a : ℝ) : Prop where
  location : physical B T (point B t y) = x
  spatial : ∀ j, normal (dir B) T.h (point B t y) j = a * ν j
  temporal : dx 0 T.h (point B t y) = a * D

theorem cap_rate {B : Box} {T : Tile I} {t x : X} {y : Vec} {ν : Vec} {D a : ℝ}
    (h : Matches B T t y x ν D a) :
    cap B T t y = a * ∑ i, relative (T.m.phase i) x ν D := by
  change pull (dir B) T.h (current T.m) (dir B) (point B t y) = _
  rw [face_rate (show dir B ≠ 0 from Fin.succ_ne_zero _)]
  have loc : warp (dir B) T.h (point B t y) = x := h.location
  simp only [loc,h.spatial,h.temporal]
  exact normal_rate _ _ _ _ _

structure Surface where
  compression : Vec → ℝ
  shock : Vec → ℝ
  slip : Vec → ℝ

def Event (B : Box) (L R : Tile I) (J : Surface) (y : Vec) : Prop :=
  ∃ (x : X) (ν : Vec) (D a : ℝ) (c s j : I → ℝ),
    0 < a ∧ dot ν ν = 1 ∧ Matches B L B.b y x ν D a ∧ Matches B R B.a y x ν D a ∧
    (∀ i, Joint (L.m.phase i) (R.m.phase i) x ν D (c i) (s i) (j i)) ∧
    J.compression y = a * ∑ i, c i ∧ J.shock y = a * ∑ i, s i ∧ J.slip y = a * ∑ i, j i

structure Sewn (B : Box) (L R : Tile I) (J : Surface) : Prop where
  matching : ∀ᵐ y ∂plane B (dir B), Event B L R J y
  left : Integrable (cap B L B.b) (plane B (dir B))
  right : Integrable (cap B R B.a) (plane B (dir B))
  reversible : Integrable J.compression (plane B (dir B))
  front : Integrable J.shock (plane B (dir B))
  friction : Integrable J.slip (plane B (dir B))

variable {B : Box} {L R : Tile I} {J : Surface}

theorem event_rate {y : Vec} (h : Event B L R J y) :
    cap B R B.a y - cap B L B.b y = J.compression y + J.shock y + J.slip y ∧
    0 ≤ J.shock y ∧ 0 ≤ J.slip y := by
  obtain ⟨x,ν,D,a,c,s,j,ha,_,l,r,law,hc,hs,hj⟩ := h
  rw [cap_rate r,cap_rate l,hc,hs,hj]
  refine ⟨?_,mul_nonneg ha.le (sum_nonneg (fun i _ => (joint_rate (law i)).2.1)),
    mul_nonneg ha.le (sum_nonneg (fun i _ => (joint_rate (law i)).2.2))⟩
  rw [←mul_sub,←sum_sub_distrib,←mul_add,←mul_add,←sum_add_distrib,←sum_add_distrib]
  exact congrArg (a * ·) (sum_congr rfl fun i _ => (joint_rate (law i)).1)

def area (B : Box) (f : Vec → ℝ) := ∫ y, f y ∂plane B (dir B)

theorem seam_balance (h : Sewn B L R J) :
    flux B (field B R) (dir B) B.a - flux B (field B L) (dir B) B.b =
      area B J.compression + area B J.shock + area B J.slip ∧
    0 ≤ area B J.shock ∧ 0 ≤ area B J.slip := by
  refine ⟨?_,integral_nonneg_of_ae (h.matching.mono fun _ e => (event_rate e).2.1),
    integral_nonneg_of_ae (h.matching.mono fun _ e => (event_rate e).2.2)⟩
  have e : (∫ y, cap B R B.a y - cap B L B.b y ∂plane B (dir B)) =
      ∫ y, J.compression y + J.shock y + J.slip y ∂plane B (dir B) :=
    integral_congr_ae (h.matching.mono fun _ t => (event_rate t).1)
  erw [integral_sub h.right h.left, integral_add (h.reversible.add h.front) h.friction,
    integral_add h.reversible h.front] at e
  exact e

end Kasumi.Coupled.Seam
#print axioms Kasumi.Coupled.Seam.gas_flux
#print axioms Kasumi.Coupled.Seam.joint_rate
#print axioms Kasumi.Coupled.Seam.normal_rate
#print axioms Kasumi.Coupled.Seam.cap_rate
#print axioms Kasumi.Coupled.Seam.event_rate
#print axioms Kasumi.Coupled.Seam.seam_balance
