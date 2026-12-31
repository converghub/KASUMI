import ImpactHullPhysical

/-! Same-speed, same-vorticity experiments with an arbitrary finite set of retained velocity germs. Any attempted estimate below the certified floor fails on a genuine trial. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}

open Coupled Atlas Atlas.Realization
open Crossing (Profile Params)
open Rail (Rig)
open Rim (Arc)


theorem mount (P : Params) (G : StiffPhase.EOS) (C : Arc) {M A B ξ : ℝ}
    (hm : 0 ≤ M) (y z ω : ℝ) (hk : M = 0 → y = 0 ∧ z = 0)
    (hp : Rim.gap C < 1/P.γ) (hb : Band C A B) (he : ξ ∈ Ioo (0:ℝ) 1)
    (L : Finset ℝ) :
    ∃ f : Profile, ∃ v : Vec, v 1 = y ∧ v 2 = z ∧ (∀ t ∈ L, f.u t = f.u anchor) ∧
      Allowed ⟨P,G,C,v,M,ω,A,B,insert anchor (L : Set ℝ),f,ξ⟩ := by
  obtain ⟨f,v,hf,hy,hz,hl⟩ := calibrate P hm y z ω hk L
  exact ⟨f,v,hy,hz,hl,hm,hf,mem_insert _ _,hp,hb,he,no_atoms C (L.finite_toSet.insert _)⟩

variable {s : Setting} {d : Pin}

theorem fails (h : Ready F) (hs : Allowed s) (hb : Checked F.p F.t b)
    (hu : Interior F u) (hd : Pinned F d) (c : ℝ) (hr : R < ↑(unavoidable b d)) :
    ∃ x r g, Trial s F.t x r g ∧ Obs F s r g ∧ R < |signal s F.t r g b.atom-c| := by
  by_contra! hn
  have hh : Physical F s b.atom c R := fun x r g ht ho => hn x r g ht ho
  exact not_le.mpr hr (compulsory h hb hu hd ((physical_iff h hs).mp hh)).2.2

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.mount
#print axioms Kasumi.Impact.Port.Hull.fails
