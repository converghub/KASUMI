import ImpactRimHeat
import ImpactRailControl

/-! Finite-volume balances on a chamber containing the curved and planar
contacts and the shock. The chamber stays in the physical strip throughout
the interval of strong ellipticity of the solid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

variable (r : Rig) (f : Profile) (c : Arc) (i j : Bool) (x : X) (y : Vec)

open Control

structure Sample (r : Rig) (c : Arc) (ws : List Wall) (a b : ℝ) : Prop where
  time : a < b
  compact : IsCompact (_root_.closure (cell (slab a b ws)))
  inside : cell (slab a b ws) ⊆ domain r c
  crosses : ∃ t z, Rail.junction r t z ∈ cell (slab a b ws)

def ledger (ws : List Wall) (a b : ℝ) :=
  Control.ledger (mesh r f c) (loads r f c) ws a b

def chamber (T : ℝ) :=
  box ![r.D*(T/2)-1, -2-c.R, -(c.R/2)] ![r.D*(T/2)+1, 2, c.R/2] []

def crossing (t z : ℝ) : X := ![t,r.D*t,Cylinder.height c.R z,z]

theorem common (t z : ℝ) :
    level (graph c) (crossing r c t z) = 0 ∧ level (shock r.D) (crossing r c t z) = 0 := by
  simp [level_eq,Curved.shock_level,crossing]

variable {r f c} {ws : List Wall} {a b : ℝ}

theorem sees (h : Sample r c ws a b) : Rail.Sees r (Control.unit (slab a b ws)) :=
  Rail.sees ⟨h.time,h.compact,h.inside.trans inter_subset_left,h.crosses⟩

theorem balance (h : Sample r c ws a b) :
    let m := ledger r f c ws a b
    Flow.Distribution (mesh r f c) (loads r f c) (cell (slab a b ws)) ∧
    (∀ n k, net (mesh r f c) (Flow.flux n k) (slab a b ws) (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs (loads r f c) n k) (mesh r f c)
        (Control.unit (slab a b ws))) ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  have h₁ := restricted r f c h.inside
  have h₂ := positive (f := f) c (sees h)
  have h₃ := smooth r f c
  exact ⟨Flow.distributional h₃ h₁,phase_flux h.compact h₃ h₁,
    closed h.time h.compact h₃ h₁ (measurable r f c),h₂ 0,h₂ 1,h₂ 2,h₂ 3,h₂ 4⟩

theorem contains {T Y z : ℝ} (hT : 0 < T) (hl : -2-c.R < Y) (hy : Y < 2)
    (hz : |z| < c.R/2) :
    (![T/2,r.D*(T/2),Y,z] : X) ∈ cell (slab 0 T (chamber r c T)) := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hz
  simp [chamber,slab,box,cell,after_eq,before_eq,ha,hb,hl,hy]
  all_goals linarith

theorem arc_inside {T z : ℝ} (hT : 0 < T) (hz : |z| < c.R/2) :
    crossing r c (T/2) z ∈ cell (slab 0 T (chamber r c T)) := by
  apply contains hT _ _ hz
  · rw [Cylinder.height_eq c.R z hz]
    have he : Real.sqrt (c.R^2 - z^2) ≤ c.R :=
      (Real.sqrt_le_iff.mpr ⟨c.radius.le,sub_le_self _ (sq_nonneg _)⟩)
    linarith
  linarith [Cylinder.height_lt c.R c.radius z]

theorem sample {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    Sample r c (chamber r c T) 0 T := by
  refine ⟨hT,box_bounded _ _ _ _ _,?_,T/2,0,contains hT (by linarith [c.radius])
    (by norm_num) (by rw [abs_zero]; exact half_pos c.radius)⟩
  intro z hz
  simp only [chamber,slab,box,cell,mem_inter_iff,after_eq,before_eq,mem_setOf_eq] at hz
  obtain ⟨h₁,h₂,_,_,_,h₃,h₄,h₅,_⟩ := hz
  exact ⟨⟨h₁,(lt_div_iff₀' r.d.stiffness).mp (h₂.trans_le ht),h₃⟩,abs_lt.mpr ⟨h₄,h₅⟩⟩

theorem complete_sample : Sample r c (chamber r c (Rail.horizon r)) 0 (Rail.horizon r) :=
  sample Rail.horizon_pos (min_le_left _ _)

theorem complete_physics
    (hx : x ∈ cell (slab 0 (Rail.horizon r) (chamber r c (Rail.horizon r)))) :
    x ∈ domain r c ∧ (∀ hz : x 2 < 2, 1 ≤ x 2 →
      ∀ l, Rail.SolidStrong r.d (Rail.phase r true l) (Rail.speed r l)
        (Rail.stretchJ r l) r.o.ρ x hz) := by
  have hs := complete_sample.inside hx
  have ht := (slab_domain _ _ _).subset hx
  refine ⟨hs,fun hz hy => ?_⟩
  exact (Rail.ellipticity x hs.1.1 ht.1.2 hy hz).2

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.common
#print axioms Kasumi.Impact.Atlas.Rim.sees
#print axioms Kasumi.Impact.Atlas.Rim.balance
#print axioms Kasumi.Impact.Atlas.Rim.contains
#print axioms Kasumi.Impact.Atlas.Rim.arc_inside
#print axioms Kasumi.Impact.Atlas.Rim.sample
#print axioms Kasumi.Impact.Atlas.Rim.complete_sample
#print axioms Kasumi.Impact.Atlas.Rim.complete_physics
