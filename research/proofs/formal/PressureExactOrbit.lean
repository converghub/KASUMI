import PressureExactTransfer
import PressureWorkSolver

/-! All coordinates of an exact finite CG iterate are evaluable over the same parameter field. No invertibility assumption is required. -/
noncomputable section
namespace Kasumi.PressureExact
open Finset PressureWork
variable {V : Type*} {x : ℝ} {y : ℂ}

def Reach (x : ℝ) (y : ℂ) (u : Vec V) := ∃ w : V → ℂ, ∀ i, Tracks x y (u i) (w i)

theorem reach_zero : Reach x y (0 : Vec V) :=
  ⟨0,fun _ => tracks_zero⟩

variable {u v : Vec V} {s : ℝ}

theorem reach_add (hu : Reach x y u) (hv : Reach x y v) : Reach x y (u+v) := by
  obtain ⟨w,hw⟩ := hu
  obtain ⟨z,hz⟩ := hv
  exact ⟨w+z,fun i => tracks_add (hw i) (hz i)⟩

theorem reach_sub (hu : Reach x y u) (hv : Reach x y v) : Reach x y (u-v) := by
  obtain ⟨w,hw⟩ := hu
  obtain ⟨z,hz⟩ := hv
  exact ⟨w-z,fun i => tracks_sub (hw i) (hz i)⟩

theorem reach_smul {z : ℂ} (hs : Tracks x y s z) (hu : Reach x y u) :
    Reach x y (s • u) := by
  obtain ⟨w,hw⟩ := hu
  exact ⟨z • w,fun i => tracks_mul hs (hw i)⟩

variable [Fintype V]

theorem reach_dot (hu : Reach x y u) (hv : Reach x y v) :
    ∃ r, Tracks x y (dot V u v) r := by
  obtain ⟨w,hw⟩ := hu
  obtain ⟨z,hz⟩ := hv
  rw [dot_sum]
  exact ⟨∑ i, w i*z i,tracks_sum _ (fun i => tracks_mul (hw i) (hz i))⟩

variable (L : Vec V →ₗ[ℝ] Vec V) (h : Related x y)
  (hl : ∀ z, Reach x y z → Reach x y (L z)) (b : Vec V)

def covered (x : ℝ) (y : ℂ) (s : ExactCG.State (Vec V)) :=
  Reach x y s.x ∧ Reach x y s.r ∧ Reach x y s.p

include h hl

theorem cg_preserves {st : ExactCG.State (Vec V)} (hs : covered x y st) :
    covered x y (ExactCG.step (dot V) L st) := by
  unfold ExactCG.step
  split
  · exact hs
  obtain ⟨hx,hr,hp⟩ := hs
  obtain ⟨r,hr'⟩ := reach_dot hr hr
  obtain ⟨p,hp'⟩ := reach_dot hp (hl _ hp)
  have ha : Tracks x y (ExactCG.alpha (dot V) L st) (r/p) :=
    tracks_div h hr' hp'
  have hc : Reach x y (ExactCG.residual (dot V) L st) :=
    reach_sub hr (reach_smul ha (hl _ hp))
  obtain ⟨c,hc'⟩ := reach_dot hc hc
  have hb : Tracks x y (ExactCG.beta (dot V) L st) (c/r) :=
    tracks_div h hc' hr'
  exact ⟨reach_add hx (reach_smul ha hp),hc,reach_add hc (reach_smul hb hp)⟩

theorem cg_reach (hb : Reach x y b) (n : ℕ) :
    Reach x y (ExactCG.solve (dot V) L b 0 n) := by
  suffices covered x y (ExactCG.run (dot V) L b 0 n) from this.1
  induction n with
  | zero =>
    have hs := reach_sub hb (hl _ reach_zero)
    exact ⟨reach_zero,hs,hs⟩
  | succ n ih => exact cg_preserves L h hl ih

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.reach_zero
#print axioms Kasumi.PressureExact.reach_add
#print axioms Kasumi.PressureExact.reach_sub
#print axioms Kasumi.PressureExact.reach_smul
#print axioms Kasumi.PressureExact.reach_dot
#print axioms Kasumi.PressureExact.cg_preserves
#print axioms Kasumi.PressureExact.cg_reach
