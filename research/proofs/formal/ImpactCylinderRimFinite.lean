import ImpactCylinderRimNear

/-! A finite five-measurement instrument. Decoding is by the inverse
of a certified nonsingular real 5 by 5 matrix. No reference state
is an input. The test on the matrix is independent of the flow. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


variable {r c} {p k T a b ε : ℝ} (hp : 0 < p) {n N : ℕ} {w : ℕ → ℝ}

def finiteRecovery (v : Vec) (hp : 0 < p) (hb : Band c a b)
    (n : ℕ) (y : CappedView c p a b → ℝ) : Channels :=
  Function.invFun (lensDesign c (cutDesign hp n)) (y ∘ sampledView v hp hb n)

def finiteBook (v : Vec) (hp : 0 < p) (hb : Band c a b) (n : ℕ) (T : ℝ) (N : ℕ) (s : ℝ)
    (y : CappedView c p a b → ℝ) :=
  liftHeat T N s (finiteRecovery v hp hb n y)

theorem finite_bijective (hk : dragFloor p < k)
    (hn : closeRows (lensDesign c (cutDesign hp n)) (idealOperator p) (allowance p k)) :
    Function.Bijective (lensDesign c (cutDesign hp n)) := by
  suffices hi : Function.Injective (lensDesign c (cutDesign hp n)) from
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  intro x y he
  funext i
  have h := finite_bound c hp hk hn (x-y) (ε:=0) (fun j => by simp [map_sub,he]) i
  simpa [sub_eq_zero] using h

theorem finite_upper (hb : Band c a b) (hk : dragFloor p < k)
    (hn : closeRows (lensDesign c (cutDesign hp n)) (idealOperator p) (allowance p k))
    (hN : 0 < N) (hw : Relax.Admissible 1 w N) (hs : implicitUnit T N ≤ |w N|) :
    globalRisk r f c v p T a b ε N w (finiteBook v hp hb n T N (w N)) (max (1+2/p) k*ε) := by
  intro q g hq y hy
  have hh := hq.admissible
  rw [(solver_book g v hh.fixed hb hh.start (hh.duration.le.trans (min_le_left _ _)) hN hw).2]
  apply (lift_distance hh.start hN hs (hw.2 N le_rfl) _ _).mpr
  have he : lensDesign c (cutDesign hp n) (finiteRecovery v hp hb n y) =
      y ∘ sampledView v hp hb n := Function.invFun_eq ((finite_bijective hp hk hn).2 _)
  refine finite_bound c hp hk hn (finiteRecovery v hp hb n y -
    physicalChannels (report q g c v T a b)) ?_
  intro i
  rw [map_sub,he,Pi.sub_apply,← sampled_law g v hp hb hh]
  exact hy _

theorem finite_design (c : Arc) (hk : dragFloor p < k) :
    ∀ᶠ n : ℕ in atTop, closeRows (lensDesign c (cutDesign hp n)) (idealOperator p) (allowance p k) ∧
      Function.Bijective (lensDesign c (cutDesign hp n)) :=
  (close_eventually c hp (allowance_pos hp hk)).mono fun _ hn => ⟨hn,finite_bijective hp hk hn⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.finite_bijective
#print axioms Kasumi.Impact.Atlas.Cylinder.finite_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.finite_design
