import ImpactArcObserverInterval
import ImpactFourOmit

/-! Localization of the four measurement geometry. The energy is tilted by the actual first derivative at the hidden state and its residual is rescaled quadratically. Every strict supporting gap then scales by the same square. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

variable {p : Plane} {F G : Plane → ℝ} {A V : Set Plane} {a u P T : ℝ}

structure Sample where
  x : Plane
  u : ℝ
  d : Dual Plane

def germAt (F : Plane → ℝ) (p : Plane) : Sample := ⟨p,F p,fderiv ℝ F p⟩
def gap (j k : Sample) := k.u - (j.u + j.d (k.x - j.x))
def linked (j k : Sample) := 0 < gap j k ∧ 0 < gap k j

def row (i : Four.Site) : Sample := ⟨Four.x i,(Four.data i).U,Four.g i⟩
def central (u P T : ℝ) : Sample := ⟨Four.p,u,slope P T⟩
def mid : ℝ := 148 / 5
def base : Dual Plane := slope 10 2

def position (b : Sample) (a : ℝ) (x : Plane) := b.x + a • (x - Four.p)
def scaled (b : Sample) (a : ℝ) (j : Sample) : Sample :=
  ⟨position b a j.x, b.u + a * b.d (j.x - Four.p) +
    a^2 * (j.u - mid - base (j.x - Four.p)), b.d + a • (j.d - base)⟩

theorem distinct_position (b : Sample) (ha : 0 < a) : Function.Injective (position b a) := by
  intro x y he
  exact sub_left_inj.mp (smul_right_injective Plane ha.ne' (add_left_cancel he))

theorem coincide (b j : Sample) : scaled b 0 j = b := by simp [scaled,position]
theorem preserve (b : Sample) (a : ℝ) : scaled b a (central mid 10 2) = b := by
  simp [scaled,central,position,base]

theorem gap_eq (b : Sample) (a : ℝ) (j k : Sample) :
    gap (scaled b a j) (scaled b a k) = a^2 * gap j k := by
  simp only [gap,scaled,position,add_sub_add_left_eq_sub,←smul_sub,sub_sub_sub_cancel_right,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,map_smul,smul_eq_mul,map_sub]
  ring

theorem scale_linked (b : Sample) (ha : 0 < a) (j k : Sample) :
    linked (scaled b a j) (scaled b a k) ↔ linked j k := by
  simp only [linked, gap_eq, mul_pos_iff_of_pos_left (sq_pos_of_pos ha)]

theorem linked_tests (i : Four.Site) :
    linked (row i) (central u P T) ↔ Four.Tests i u P T := by
  simp only [linked,gap,sub_pos]
  rfl

theorem linked_symm {j k : Sample} (h : linked j k) : linked k j :=
  h.symm

theorem linked_ne {j k : Sample} (h : linked j k) : j.x ≠ k.x := by
  intro he
  simp only [linked,gap,he,sub_self,map_zero,add_zero,sub_pos] at h
  exact h.1.asymm h.2

theorem linked_tangent {x y : Plane} :
    linked (germAt F x) (germAt G y) ↔ tangent F x y < G y ∧ tangent G y x < F x := by
  simp only [linked,gap,sub_pos]
  rfl

theorem germ_eq {x : Plane} (h : G =ᶠ[𝓝 x] F) : germAt G x = germAt F x := by
  rw [germAt,germAt,h.eq_of_nhds,h.fderiv_eq]

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.distinct_position
#print axioms Kasumi.Impact.Atlas.ArcObserver.coincide
#print axioms Kasumi.Impact.Atlas.ArcObserver.preserve
#print axioms Kasumi.Impact.Atlas.ArcObserver.gap_eq
#print axioms Kasumi.Impact.Atlas.ArcObserver.scale_linked
#print axioms Kasumi.Impact.Atlas.ArcObserver.linked_tests
#print axioms Kasumi.Impact.Atlas.ArcObserver.linked_symm
#print axioms Kasumi.Impact.Atlas.ArcObserver.linked_ne
#print axioms Kasumi.Impact.Atlas.ArcObserver.linked_tangent
#print axioms Kasumi.Impact.Atlas.ArcObserver.germ_eq
