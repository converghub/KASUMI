import ImpactWindowMach

/-! Incoming and outgoing data on the travelling interface of the transformed mesh. The gas traces here are the two actual neighbours of the face. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

open Curved (shock)

def boundary (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) (y : Vec) :=
  meet (shock r.D) (Reinforced.mesh S (Rim.stack r f c false))
    (Reinforced.mesh S (Rim.stack r f c true)) y

theorem domain_time (r : Rig) (x : X) :
    x ∈ Rim.domain r c ↔ x 0 ∈ Ioo 0 (Reinforced.window r) ∧
      x 2 < 2 ∧ |x 3| < c.R/2 := by
  change ((0 < x 0 ∧ r.d.k*x 0 < r.d.ν ∧ x 2 < 2) ∧ |x 3| < c.R/2) ↔ _
  rw [mem_Ioo,Reinforced.window,lt_div_iff₀ r.d.stiffness,mul_comm (x 0)]
  simp only [and_assoc]

variable (y : Vec)

theorem contacts (h : MaterialConditions r k₀ S) (v : Models r)
    (hy : face (shock r.D) y 2 < 2) :
    Flow.Contacts (curved r f c (Stability.heat v)) (boundary r f c S y) := by
  have hp := packet f c h
  rw [boundary,Reinforced.meet_mesh]
  exact Reinforced.contacts (preserves f c r S _)
    (Reinforced.every_near hp.1 _ _ _) (Reinforced.every_near hp.2 _ _ _)
    (curved_front v f c y hy)

theorem gas_side (r : Rig) (S : Material) (j : Bool) (s : ℝ)
    (hy : face (shock r.D) y 2 = -1/2) (i : Bool) :
    (near (shock r.D) s (Reinforced.mesh S (Rim.stack r f c j)) y).phase i =
      Crossing.branch f r.p (sideState r j) r.D := by
  have hn : ¬level (Rim.graph c) (face (shock r.D) y) ≤ 0 := by
    rw [Rim.level_eq,sub_nonpos,hy]
    linarith [Cylinder.height_lt c.R c.radius (face (shock r.D) y 3)]
  rw [Reinforced.near_mesh,Rim.adjacent,if_neg hn,Rail.adjacent,if_pos
    (show face (shock r.D) y 2 ≤ 0 by rw [hy]; norm_num)]
  exact Reinforced.fluid_unchanged S (b := Crossing.branch f r.p (sideState r j) r.D) rfl

def Measured (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material)
    (y : Vec) (i : Bool) (M N ω : ℝ) :=
  let e := boundary r f c S y
  let x := point e
  Seam.Gas (Crossing.gas r.p) (e.l.phase i) x (incoming r f x) ∧
  Seam.Gas (Crossing.gas r.p) (e.r.phase i) x
    (Crossing.moving f (Crossing.down r.p) r.D x) ∧
  FrontHeat.mach (Crossing.gas r.p) (incoming r f x) = M ∧
  (NormalTrace.u axis (incoming r f x) - r.D) /
    Real.sqrt ((Crossing.gas r.p).γ * (e.l.phase i).p x / (e.l.phase i).ρ x) = N ∧
  Crossing.curlZ (e.l.phase i) x = ω ∧
  Crossing.curlZ (e.r.phase i) x = ω / (Crossing.down r.p).m ∧
  (ω ≠ 0 → |Crossing.curlZ (e.r.phase i) x| < |ω|)

theorem measured_mach (S : Material) {M N ω : ℝ} (hy : face (shock r.D) y 2 = -1/2)
    (ho : Observable r f (face (shock r.D) y) M N ω) (i : Bool) :
    Measured r f c S y i M N ω := by
  dsimp only [Measured,boundary,meet,point]
  rw [gas_side f c y r S false _ hy i,gas_side f c y r S true _ hy i]
  exact ⟨Crossing.gas_branch _ _ _ _ _,Crossing.gas_branch _ _ _ _ _,
    ho.lab,ho.normal,ho.curl,ho.post,ho.stronger⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.domain_time
#print axioms Kasumi.Impact.Atlas.Rail.Window.contacts
#print axioms Kasumi.Impact.Atlas.Rail.Window.gas_side
#print axioms Kasumi.Impact.Atlas.Rail.Window.measured_mach
