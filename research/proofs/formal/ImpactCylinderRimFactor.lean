import ImpactCylinderRimRatios

/-! All eight terms of the physical comparison factor through five heats.
The normalized solver history is arbitrary within its admissibility
interval. Only its last velocity enters any of the three numerical terms. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open CompareFV

abbrev EightVector := Fin 8 → ℝ

def liftHeat (T : ℝ) (N : ℕ) (s : ℝ) (x : Channels) : EightVector :=
  ![x 0,x 1,x 2,x 3,x 4,x 1,timeGain T N * x 1,solveGain T N s * x 1]

def scaledPath (u : ℝ) (w : ℕ → ℝ) (i : ℕ) := u * w i

def solveBook (T a b : ℝ) (N : ℕ) (w : ℕ → ℝ) :=
  let u := amplitude r a b
  let h := meshStep T N
  Balance.allocation Relax.scheme (Relax.curve u 0) (Relax.grid 0 h)
    (Relax.track u (Relax.be u h)) (Relax.track u (scaledPath u w)) N 0 T
    (report r f c v T a b)

variable {r c} {T a b : ℝ} {N : ℕ} {w : ℕ → ℝ}

theorem rescaled {u : ℝ} (hu : 0 < u) (hw : Relax.Admissible 1 w N) :
    Relax.Admissible u (scaledPath u w) N := by
  refine ⟨by simp [scaledPath,hw.1],fun i hi => ?_⟩
  rw [scaledPath,abs_mul,abs_of_pos hu]
  exact mul_le_of_le_one_right hu.le (hw.2 i hi)

theorem pack_lift {m : Balance.Ledger} {s : ℝ} {x : EightVector}
    (h₀ : x 0 = m.front) (h₁ : x 1 = m.drag) (h₂ : x 2 = m.fluid) (h₃ : x 3 = m.solid)
    (h₄ : x 4 = m.slip) (h₅ : x 5 = m.drag) (h₆ : x 6 = timeGain T N * m.drag)
    (h₇ : x 7 = solveGain T N s * m.drag) : x = liftHeat T N s (physicalChannels m) := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  exact h₇

theorem solver_book (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N) :
    let u := amplitude r a b
    let m := report r f c v T a b
    let z := Relax.track u (scaledPath u w)
    let x := solveBook r f c v T a b N w
    (∑ i, x i) = Balance.reading z N m ∧
    x = liftHeat T N (w N) (physicalChannels m) := by
  intro u m z x
  have hu := amplitude_positive r hb.ordered
  have hh : 0 < meshStep T N := div_pos hT (Nat.cast_pos.mpr hn)
  have tr := Relax.trial 0 hu hh (rescaled hu hw)
  rw [last_step hn] at tr
  have hc : Balance.Closed m := (band_balance f v hb hT ht).2.2.1
  obtain ⟨hs,hx,hy,hz,_⟩ := Film.allocation hc hT.le tr
  have hm : m.last = m.first := stored_constant f c v hD
  have hd : m.drag = u^2 - Relax.decay u 0 T ^ 2 := drag_exact f v c hD hb.ordered hT
  rw [hm,tr.initial.2] at hx
  refine ⟨hs,pack_lift rfl rfl rfl rfl rfl ?_ ?_ ?_⟩
  · rw [hd]
    unfold x solveBook
    rw [hx]
    simp only [Relax.track,Relax.curve,Relax.energy,Relax.initial_decay,u]
    ring
  · rw [hd,ratio_time _ hT]
    unfold x solveBook
    rw [hy]
    simp only [Relax.track,Relax.curve,Relax.energy,u]
    ring
  rw [hd,ratio_solve _ _ hT]
  unfold x solveBook
  rw [hz]
  simp only [Relax.track,Relax.energy,scaledPath,u]
  ring

theorem solver_read (hT : 0 < T) (hb : Band c a b) (hD : r.D = 0)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    {p : ℝ} (h : 0 < p) :
    liftHeat T N (w N)
      (closedDecode p fun k => thermalRead (compactLens p h k) r f c v T a b) =
      solveBook r f c v T a b N w := by
  rw [capped_measure f v h hD hb hT ht,compact_inverse _ h.ne',
    (solver_book f v hD hb hT ht hn hw).2]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.rescaled
#print axioms Kasumi.Impact.Atlas.Cylinder.pack_lift
#print axioms Kasumi.Impact.Atlas.Cylinder.solver_book
#print axioms Kasumi.Impact.Atlas.Cylinder.solver_read
