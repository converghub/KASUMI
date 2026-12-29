import ImpactTransport
import ImpactPlate

/-! Every point labelled solid has a unique original material
coordinate. The characteristic surface swept out by the velocity
jump is excluded only from differentiability of the motion. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

def wall (S : Stack) (t : ℝ) := S.depth + S.speed * max (t - S.arrive) 0
def front (S : Stack) (t : ℝ) := S.depth + S.solid.c * (t - S.arrive)
def motion (S : Stack) := plateMotion d S.solid S.speed S.depth S.arrive
def position : Vec := ![z 1,y b z,z 3]

theorem chart : plateChart b (z 0) (position b z) = z := by
  funext k
  fin_cases k <;> simp [plateChart,position,y]

theorem right_solid (S : Stack) : S.material z = .solid ↔ wall S (z 0) < z 1 := by
  by_cases ht : z 0 ≤ S.arrive
  · simp only [Stack.material,if_pos ht,wall,max_eq_right (sub_nonpos.mpr ht),
      mul_zero,add_zero]
    by_cases hx : z 1 ≤ S.depth
    · rw [iff_false_intro (not_lt.mpr hx)]
      split_ifs <;> simp_all
    simp [hx,not_le.mp hx,not_le.mpr (S.deep.trans (not_le.mp hx))]
  simp only [Stack.material,if_neg ht,wall,max_eq_left (sub_nonneg.mpr (le_of_not_ge ht))]
  split_ifs <;> simp_all [←not_le]

theorem plate_selection (hs : S.material z = .solid) :
    plateSpeed S z = if z 1 ≤ front S (z 0) then S.speed else 0 := by
  unfold plateSpeed front
  split
  · rename_i ht
    have h := (right_solid z S).mp hs
    rw [wall,max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero] at h
    rw [if_neg (not_le.mpr ((add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos S.solid.speed.le (sub_nonpos.mpr ht))).trans_lt h))]
  rfl

theorem body (hz : z ∈ w.box) (hs : S.material z = .solid) :
    field d w b i z = plate d S.solid (if z 1 ≤ front S (z 0) then S.speed else 0) b := by
  have k := classification d w b i z hz
  rw [kind,hs] at k
  exact k.trans (by rw [plate_selection z hs])

theorem material (S : Stack) (h : S.Oriented) (hs : S.material z = .solid) :
    ∃! Y, S.depth < Y 0 ∧ motion d S (z 0) Y = position b z := by
  obtain ⟨hi,he⟩ := plate_motion_bijective d S.solid h S.depth S.arrive (z 0)
  obtain ⟨Y,hy⟩ := he (position b z)
  refine ⟨Y,⟨?_,hy⟩,fun T hT => hi (hT.2.trans hy.symm)⟩
  have k := (right_solid z S).mp hs
  change S.depth + S.speed * max (z 0 - S.arrive) 0 < position b z 0 at k
  rw [←hy,←plate_motion_face d S.solid S.speed S.depth S.arrive (z 0) ![S.depth,0,0] rfl] at k
  change S.depth + Solid.position S.solid S.speed (z 0-S.arrive) (S.depth-S.depth) <
    S.depth + Solid.position S.solid S.speed (z 0-S.arrive) (Y 0-S.depth) at k
  rwa [add_lt_add_iff_left,(Solid.position_strict S.solid h _).lt_iff_lt,
    sub_lt_sub_iff_right] at k

theorem deformation (h : S.Oriented) (hz : z ∈ w.box) (hs : S.material z = .solid)
    (hf : z 1 ≠ front S (z 0)) :
    let B := field d w b i z
    ∃! Y : Vec, S.depth < Y 0 ∧ motion d S (z 0) Y = position b z ∧
      HasDerivAt (fun t => motion d S t Y) (B.v z) (z 0) ∧
      ∃ L : Vec →L[ℝ] Vec, HasFDerivAt (motion d S (z 0)) L Y ∧
        ∀ j k, L (Pi.single k 1) j = B.F z j k := by
  intro B
  obtain ⟨Y,⟨hl,hy⟩,hu⟩ := material d b z S h hs
  refine ⟨Y,⟨hl,hy,?_⟩,fun T hT => hu T ⟨hT.1,hT.2.1⟩⟩
  have hx : Y 0 ≠ S.depth + S.solid.c * (z 0-S.arrive) := by
    intro he
    apply hf
    change position b z 0 = _
    rw [←hy,motion,plate_ahead _ _ _ _ _ _ _ he.ge]
    exact he
  unfold motion at hy
  have p := plate_eulerian d S.solid h S.depth S.arrive (z 0) Y hx b
  dsimp only at p
  rw [hy,chart] at p
  unfold B
  rw [body d w b i z hz hs]
  exact p.2.2.2

theorem gas (h : S.Oriented) (hz : z ∈ w.box) (hg : S.material z = .gas) :
    Entropy.GasState S.gas.a.g (field d w b i z) z (w.specificEntropy 0 z) := by
  have he := classification d w b i z hz
  rw [kind,hg] at he
  have ht := w.thermodynamics h 0 z
  rw [hg] at ht
  rw [show field d w b i z = w.field z from he]
  exact ht

theorem solid (h : S.Oriented) (ht : d.start ≤ w.start) (hz : z ∈ w.box)
    (hs : S.material z = .solid) :
    let B := field d w b i z
    B.solid = true ∧ 0 < jac (B.F z) ∧ B.ρ z * jac (B.F z) = S.solid.ρ ∧
    0 < B.θ z ∧ 0 < B.e z ∧ 0 < viscosity B z ∧ 0 < stress B z 2 1 := by
  dsimp only
  rw [body d w b i z hz hs]
  let u := if z 1 ≤ front S (z 0) then S.speed else 0
  have a : 0 ≤ u := by unfold u; split; exact S.speed_pos.le; exact le_rfl
  have c : u < S.solid.c := by unfold u; split; exact h; exact S.solid.speed
  have e := plate_mass d S.solid c b z
  exact ⟨rfl,e.1,e.2,plate_positive d S.solid a c b z (ht.trans hz.1.1)⟩

theorem physical (h : S.Oriented) (ht : d.start ≤ w.start) (hz : z ∈ w.box) :
    let B := field d w b i z
    0 < B.ρ z ∧ 0 < B.θ z ∧ (B.solid = true ↔ wall S (z 0) < z 1) := by
  refine ⟨(local_solution d w b i z h hz).2,?_⟩
  rw [←right_solid]
  cases e : S.material z with
  | gas =>
    obtain ⟨_,hp,_,hf⟩ := Entropy.state_positive (gas d w b i z h hz e)
    simp [hp,hf]
  | liquid =>
    have k := (liquid d w b i z hz e).2.2
    simp [k.1,k.2.1]
  | solid =>
    have k := solid d w b i z h ht hz e
    simp [k.1,k.2.2.2.1]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.chart
#print axioms Kasumi.Impact.Solution.right_solid
#print axioms Kasumi.Impact.Solution.plate_selection
#print axioms Kasumi.Impact.Solution.body
#print axioms Kasumi.Impact.Solution.material
#print axioms Kasumi.Impact.Solution.deformation
#print axioms Kasumi.Impact.Solution.gas
#print axioms Kasumi.Impact.Solution.solid
#print axioms Kasumi.Impact.Solution.physical
