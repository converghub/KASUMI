import ImpactBoundaryBand
import ImpactBoundaryClock
import ImpactBoundaryWeak

/-! A scalar reading computed from slab lengths, two cell masses,
and the terminal exponent of the stopped path. Its equality with
the field reading does not depend on the initial caloric datum U. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

variable (d : Setup) {S : Stack} (w : Window S)

def increment (u U A B f g : ℝ) (N : ℕ) :=
  let q := scalarLedger d w u U
  q.last + exitBand S B g - (q.first + entryBand S A f) -
    q.drag + (kinetic S u - stoppedEnergy w u N)

def reading (u U A B f g : ℝ) (N : ℕ) :=
  increment d w u U A B f g N + scalarExterior d w u - scalarWork w

def vector (u U A B f g : ℝ) (N : ℕ) : Fin 8 → ℝ :=
  let q := scalarLedger d w u U
  ![q.front,q.drag,q.fluid,q.solid,q.slip,spaceError S A B f g,timeError w u N,stopError w u N]

def error (u A B f g : ℝ) (N : ℕ) :=
  spaceError S A B f g + timeError w u N + stopError w u N

variable {N : ℕ} {A B f g : ℝ} (h : S.Oriented) (hn : 0 < N)
  (ha : A ∈ Icc 0 (Hybrid.initialSpace w)) (hb : B ∈ Icc 0 (Hybrid.finalSpace w))
  (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1)

include h hn ha hb hf hg

theorem reading_eq (U : ℝ) :
    Hybrid.reading d w A B f g N = reading d w (drift d w.start) U A B f g N := by
  obtain ⟨hl,hr⟩ := losses d w h ha hb hf hg
  have he := slab_offsets d w h U
  dsimp only at he
  simp only [Hybrid.reading,hl,hr,stopped_increment d w hn,ledger_exterior d w h,
    ledger_work d w h,exterior_eq,work_eq,drag_eq,reading,increment,scalarLedger]
  linear_combination he.2 - he.1

theorem vector_eq (U : ℝ) :
    Hybrid.channels d w A B f g N = vector d w (drift d w.start) U A B f g N := by
  simp only [Hybrid.channels,heats_eq d w h U,spatial_error d w h ha hb hf hg,
    time_error d w hn,stop_error d w hn]
  rfl

omit hn ha hb hf hg in
theorem field_reading (U : ℝ) :
    reading d w (drift d w.start) U A B f g N =
      increment d w (drift d w.start) U A B f g N + fluxTotal d w ones -
        actualWork d w ones := by
  rw [reading,actual_exterior d w h,actual_work d w h,exterior_eq,work_eq]

theorem eight_sum (U : ℝ) :
    (∑ j, vector d w (drift d w.start) U A B f g N j) =
      reading d w (drift d w.start) U A B f g N := by
  rw [←vector_eq d w h hn ha hb hf hg,←reading_eq d w h hn ha hb hf hg]
  exact (Hybrid.balance d w h hn A B f g).1

theorem error_eq (U : ℝ) :
    reading d w (drift d w.start) U A B f g N - ∑ j, Solution.heating d w ones j =
      error w (drift d w.start) A B f g N := by
  rw [←reading_eq d w h hn ha hb hf hg,←Hybrid.physical,Hybrid.defect d w h hn,
    Hybrid.bias,spatial_error d w h ha hb hf hg,time_error d w hn,stop_error d w hn,
    error,add_assoc]

theorem error_bounds :
    let u := drift d w.start
    let E := error w u A B f g N
    let c₀ := bandCap S.gas.post.ρ S.gas.a.ρ S.gas.v A
    let c₁ := bandCap (S.solid.ρ / Solid.stretchRatio S.solid S.speed) S.solid.ρ S.speed B
    let c := c₀ + kinetic S u * Relax.step w N + 2 * kinetic S u * Relax.step w N
    (-c) ≤ E ∧ E < c₁ ∧ |E| ≤ max c c₁ := by
  obtain ⟨hu,hv⟩ := cap_values S h A B
  have he := Hybrid.analytic_bounds d w h hn ha hb hf hg
  have hc : Hybrid.lower d w A N =
      -(Hybrid.entryCap (S := S) A + kinetic S (drift d w.start) * Relax.step w N +
        2 * kinetic S (drift d w.start) * Relax.step w N) := by
    rw [Hybrid.lower,Hybrid.scale,kinetic_eq]
    ring
  simpa only [Hybrid.bound,hc,hu,hv,neg_neg,reading_eq d w h hn ha hb hf hg 1,
    Hybrid.physical,error_eq d w h hn ha hb hf hg 1] using he

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.reading_eq
#print axioms Kasumi.Impact.Boundary.vector_eq
#print axioms Kasumi.Impact.Boundary.field_reading
#print axioms Kasumi.Impact.Boundary.eight_sum
#print axioms Kasumi.Impact.Boundary.error_eq
#print axioms Kasumi.Impact.Boundary.error_bounds
