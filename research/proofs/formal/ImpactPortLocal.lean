import ImpactPortBox

/-! Sufficiently small joint perturbations of all five inputs can be realized by other solutions of the same coupled family. This yields local minimax errors for all eight components. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

abbrev Case (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T : ℝ) :=
  {s : Rig × Profile // Alternative r f c v T s.1 s.2}

def data (hp : 0 < p) (a b : ℝ) (m n j : ℕ) (s : Case r f c v T) :=
  device hp s.val.1 s.val.2 c v T a b m n j

def answer (a b : ℝ) (m n j : ℕ) (s : Case r f c v T) :=
  budget s.val.1 s.val.2 c v T a b m n j

def table (hp : 0 < p) (hT : 0 < T) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :=
  let hh : 0 < meshStep T n := div_pos hT (Nat.cast_pos.mpr hn)
  (projection (meshStep T n) m n j).comp (restoration hp hh hm hn hj).toLinearMap

theorem table_acts (hp : 0 < p) (hT : 0 < T) (hm : 0 < m) (hn : 0 < n) (hj : 0 < j)
    (y : Heat) : table hp hT hm hn hj y =
      lift (meshStep T n) m n j (decodeMix (meshStep T n) p m n j y) := by
  have hh : 0 < meshStep T n := div_pos hT (Nat.cast_pos.mpr hn)
  exact congrArg (lift _ m n j) (restore_eq hp hh hm hn hj y)

theorem prediction (hp : 0 < p) (hT : 0 < T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) (s : Case r f c v T) :
    table hp hT hm hn hj (data f v hp a b m n j s) = answer f v a b m n j s := by
  rw [table_acts]
  have hx := s.property.admissible
  exact (physical_mixed _ v hp hx.fixed hb hT (hx.duration.le.trans (min_le_left _ _))
    hm hn hj).2.1

theorem feasible_box (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Heat, (∀ i, |y i-device hp r f c v T a b m n j i| ≤ δ) →
      y ∈ Set.range (data (r:=r) (c:=c) (T:=T) f v hp a b m n j) := by
  obtain ⟨δ,hδ,he⟩ := neighbourhood f v hp hr hb hm hn hj
  refine ⟨δ,hδ,fun y hy => ?_⟩
  obtain ⟨q,g,hq,hg⟩ := he y ((dist_pi_le_iff hδ.le).mpr fun i => by
    rw [Real.dist_eq]; exact hy i)
  exact ⟨⟨(q,g),hq⟩,hg⟩

theorem optimal_mixed (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    (hm : 0 < m) (hn : 0 < n) (hj : 0 < j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : Heat, 0 ≤ d → (∀ i, d i ≤ δ) → ∀ B,
      (∃ F, risk (data (r:=r) (c:=c) (T:=T) f v hp a b m n j)
        (answer f v a b m n j) d F B) ↔ margin (table hp hr.start hm hn hj) d ≤ B := by
  obtain ⟨δ,hδ,he⟩ := feasible_box f v hp hr hb hm hn hj
  exact ⟨δ,hδ,fun d hd hk B =>
    sharp_box _ d (prediction f v hp hr.start hb hm hn hj)
      (fun z hz => he z (fun i => (hz i).trans (hk i))) hd B⟩

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.table_acts
#print axioms Kasumi.Impact.Port.prediction
#print axioms Kasumi.Impact.Port.feasible_box
#print axioms Kasumi.Impact.Port.optimal_mixed
