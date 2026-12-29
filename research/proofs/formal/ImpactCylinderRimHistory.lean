import ImpactCylinderRimPhase

/-! Connect the calibrated and uncalibrated estimates to the stopped
implicit trajectory used by the independent one-path certificate. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


def unitStop (T : ℝ) (N : ℕ) := stoppedMode 1 (meshStep T N)

variable {r c} {p T a b : ℝ} {N : ℕ}

theorem normalized_path (T u : ℝ) (N : ℕ) :
    scaledPath u (unitStop T N) = stoppedMode u (meshStep T N) := by
  funext i
  simp [scaledPath,unitStop,stoppedMode,Relax.stopped]

theorem normalized_stop (hT : 0 < T) (hn : 0 < N) :
    Relax.Admissible 1 (unitStop T N) N ∧ implicitUnit T N ≤ |unitStop T N N| := by
  have hh : 0 < meshStep T N := div_pos hT (Nat.cast_pos.mpr hn)
  obtain ⟨h₁,h₂,_⟩ := Relax.fraction_bounds hh
  exact ⟨Relax.admissible_stop one_pos hh h₁.le h₂.le _,
    (Relax.stopped_lag one_pos hh h₁ hn).le.trans (le_abs_self _)⟩

theorem stopped_book (r : Rig) (c : Arc) (T a b : ℝ) (N : ℕ) :
    solveBook r f c v T a b N (unitStop T N) = allocation r f c v T a b N := by
  simp only [solveBook,allocation,normalized_path]

theorem five_stopped (hp : 0 < p) (hb : Band c a b) (hD : r.D = 0) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) :
    liftHeat T N (unitStop T N N)
      (closedDecode p fun k => thermalRead (compactLens p hp k) r f c v T a b) =
      allocation r f c v T a b N := by
  rw [solver_read f v hT hb hD ht hn (normalized_stop hT hn).1 hp,stopped_book]

theorem four_stopped (hp : 0 < p) (hb : Band c a b) (hD : r.D = 0) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) :
    liftHeat T N (unitStop T N N)
      (fixedHeat p (dissipated T * amplitude r a b^2)
        fun k => thermalRead (quartetLens p hp k) r f c v T a b) =
      allocation r f c v T a b N := by
  rw [← stopped_book]
  exact exact_four f v hp hb hD hT ht hn (normalized_stop hT hn).1

theorem stopped_certified (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ n, ∀ N ≥ n,
      let x := allocation r f c v T a b N
      let s := unitStop T N N
      accepted r f c v T a b N ∧
      x = estimateBook v hp hb T N s (scan r f c p T a b) ∧
      x = knownBook v hp hb T N s (amplitude r a b) (scan r f c p T a b) ∧
      (∀ i : Fin 5, 0 < x (i.castLE (by decide))) ∧
      x 5 = x 1 ∧ 0 < x 5 ∧ x 6 < 0 ∧ x 7 < 0 := by
  obtain ⟨n,h⟩ := certified_band f v hr.fixed hb hr.start (hr.duration.le.trans (min_le_left _ _))
  refine ⟨n,fun N hN => ?_⟩
  intro x s
  have ha := h N hN
  have ht := hr.duration.le.trans (min_le_left _ _)
  obtain ⟨hn,_,_,_,hi,h₅,hpos,h₆,h₇,_⟩ := ha
  exact ⟨h N hN,(five_stopped f v hp hb hr.fixed hr.start ht hn).symm,
    (four_stopped f v hp hb hr.fixed hr.start ht hn).symm,
    fun i => (hi i).2,h₅,hpos,h₆,h₇⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.normalized_path
#print axioms Kasumi.Impact.Atlas.Cylinder.normalized_stop
#print axioms Kasumi.Impact.Atlas.Cylinder.stopped_book
#print axioms Kasumi.Impact.Atlas.Cylinder.five_stopped
#print axioms Kasumi.Impact.Atlas.Cylinder.four_stopped
#print axioms Kasumi.Impact.Atlas.Cylinder.stopped_certified
