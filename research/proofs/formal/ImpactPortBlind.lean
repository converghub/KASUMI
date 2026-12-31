import ImpactPortHidden

/-! A vanishing net error with three nonzero components can occur exactly when the normalized net drag gain is positive. The counterexamples are physical alternatives of each interior experiment. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

def zero_total (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T a b : ℝ) (m n j : ℕ) :=
  ∃ q g, Alternative r f c v T q g ∧
    let d := report r f c v T a b
    let e := report q g c v T a b
    let x := budget q g c v T a b m n j
    e.front = d.front ∧ e.fluid = d.fluid ∧ e.solid = d.solid ∧ e.slip = d.slip ∧
    sumError x = 0 ∧ x 5 < 0 ∧ 0 < x 6 ∧ x 7 < 0

theorem criterion (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    zero_total r f c v T a b m n j ↔ 0 < net (meshStep T n) n j := by
  have hh : 0 < meshStep T n := div_pos hr.start (Nat.cast_pos.mpr hn)
  constructor
  · rintro ⟨q,g,hq,_,_,_,_,h,_⟩
    have z := hq.admissible
    have ht := z.duration.le.trans (min_le_left _ _)
    rw [band_lift g v z.fixed hb z.start ht hm hn] at h
    have h₁ := (match_band g v z.fixed hb z.start ht).2.2.1
    have hd := h₁.symm ▸ release_pos (amplitude_positive q hb.ordered) z.start
    obtain ⟨hf,hs,_⟩ := shear_pos g v z hb
    exact ((cancel_iff hm hn _ j (X:=physicalChannels (report q g c v T a b)) hd hf hs).mp h).1
  intro hp
  let d := report r f c v T a b
  obtain ⟨hf,hs,hk⟩ := shear_pos f v hr hb
  let D := threshold m n d.fluid d.solid / net (meshStep T n) n j
  have hd : 0 < D := div_pos (price_positive hm hn hf hs) hp
  obtain ⟨q,g,hq,he⟩ := freely f v hr hb hd
  have z := hq.admissible
  have ht := z.duration.le.trans (min_le_left _ _)
  refine ⟨q,g,hq,congrFun he 0,congrFun he 2,congrFun he 3,congrFun he 4,?_⟩
  rw [band_lift g v z.fixed hb z.start ht hm hn,he]
  let X : Channels := ![d.front,D,d.fluid,d.solid,d.slip]
  obtain ⟨hx,hy,hz,_⟩ := signed_lift hm hn hh (X:=X) hd hf hs hk j
  exact ⟨(cancel_iff hm hn _ j (X:=X) hd hf hs).mpr ⟨hp,rfl⟩,hx,hy,hz⟩

theorem two_sweep_cancellation (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (hj : 2 ≤ j) :
    zero_total r f c v T a b m n j :=
  (criterion f v hr hb hm hn j).mpr
    (two_suffice (div_pos hr.start (Nat.cast_pos.mpr hn)) hn hj)

theorem one_sweep_boundary (hr : InteriorRun r c T) (hb : Band c a b) (hm : 0 < m) :
    zero_total r f c v T a b m 1 1 ↔ crossing < T := by
  rw [criterion f v hr hb hm Nat.one_pos]
  simpa [meshStep] using (transition hr.start).2.2

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.criterion
#print axioms Kasumi.Impact.Port.two_sweep_cancellation
#print axioms Kasumi.Impact.Port.one_sweep_boundary
