import ImpactCylinderRimRun

/-! A nonvacuous simultaneous error certificate in the translated chamber.
The only computed path entering the radii is the stopped scalar mode. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

open Control CompareFV Film

def prediction (T a b : ℝ) (N : ℕ) : Fin 8 → ℝ :=
  let m := report r f c v T a b
  let u := amplitude r a b
  let z := Relax.track u (stoppedMode u (meshStep T N))
  ![m.front,m.drag,m.fluid,m.solid,m.slip,Balance.reading z N m - total m,0,0]

def accepted (T a b : ℝ) (N : ℕ) : Prop :=
  let u := amplitude r a b
  let h := meshStep T N
  let w := stoppedMode u h
  let z := Relax.track u w
  let t := Relax.grid 0 h
  let m := report r f c v T a b
  let x := allocation r f c v T a b N
  let y := prediction r f c v T a b N
  let data := Relax.data u 0 h N w
  let R := FVTube.semiError t N data
  let S := FVTube.beError Relax.scheme t N data
  let probe := Control.unit (window r c v T a b)
  0 < N ∧
  FVTube.Checked Relax.gas Relax.scheme t N z (Relax.plan u) ∧
  (∀ j < N, 0 < Relax.residual h (w j) (w (j+1))) ∧
  (∑ i, x i) = Balance.reading z N m ∧
  (∀ i : Fin 5, x (i.castLE (by decide)) =
    Flow.heats (flight r f c v) (traction r f c v) probe i ∧
    0 < x (i.castLE (by decide))) ∧
  x 5 = x 1 ∧ 0 < x 5 ∧ x 6 < 0 ∧ x 7 < 0 ∧ x 5 + x 6 + x 7 = y 5 ∧
  (∀ i, |x i-y i| ≤ Solution.radii R S i) ∧
  ∀ α : Fin 8 → ℝ, |∑ i, α i * (x i-y i)| ≤ margin R S (α 5) (α 6) (α 7)

variable {r c} {a b T : ℝ} {N : ℕ}

theorem certificate_for_mode (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) (hr : refinement (amplitude r a b) T N) :
    accepted r f c v T a b N := by
  have hu := amplitude_positive r hb.ordered
  obtain ⟨tr,checked,hr'⟩ := comparison hu hT hr
  obtain ⟨_,hs,hf,_,_,_,_,he,hi,hl⟩ := eight_in_band f v hb hT ht tr checked
    (fun _ _ => ⟨_,rfl⟩) (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨hx,hy,hz⟩ := channel_values f v hD hb hT ht hr
  obtain ⟨h₁,h₂⟩ := signed_lags hu hT hr
  refine ⟨(refine_bound hu hT hr).1,checked,hr',hs,hf,hx,?_,hy.trans_lt h₁,hz.trans_lt h₂,
    he,hi,hl⟩
  exact hx.symm ▸ (band_balance f v hb hT ht).2.2.2.2.1

theorem certified_band (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) : ∃ n, ∀ N ≥ n, accepted r f c v T a b N := by
  obtain ⟨n,hn⟩ := fine_steps (amplitude r a b) T
  exact ⟨n,fun _ h => certificate_for_mode f v hD hb hT ht (hn _ h)⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.certificate_for_mode
#print axioms Kasumi.Impact.Atlas.Cylinder.certified_band
