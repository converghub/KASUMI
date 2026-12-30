import ImpactRailPositive
import ImpactAtlasControl
import ImpactFiberWindow

/-! The five sources and the 18 conservation laws for a moving observation
volume. No assumption places the analysis boundary away from shocks. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

open Control
variable {r f} {ws : List Wall} {a c : ℝ} {A : Set X}

theorem restricted (ha : A ⊆ domain r.d) : Flow.CoupledLaw (mesh r f) (loads r f) A :=
  ⟨Eventually.of_forall fun z hz => actual r f z (ha hz),stack_contacts r f false _,
    stack_contacts r f true _,Eventually.of_forall fun z hz => at_front r f z (ha hz).2.2⟩

structure Sample (r : Rig) (ws : List Wall) (a c : ℝ) : Prop where
  time : a < c
  compact : IsCompact (_root_.closure (cell (slab a c ws)))
  inside : cell (slab a c ws) ⊆ domain r.d
  crosses : ∃ t z, junction r t z ∈ cell (slab a c ws)

theorem sees (h : Sample r ws a c) : Sees r (Control.unit (slab a c ws)) := by
  obtain ⟨t,z,ht⟩ := h.crosses
  refine ⟨unit_nice _,unit_compact h.compact,unit_support.trans h.inside,unit_nonneg _,
    t,z,?_⟩
  filter_upwards [(cell_open _).eventually_mem ht] with w hw
  rw [Control.unit,indicator_of_mem hw]
  exact one_pos

def ledger (r : Rig) (f : Profile) (ws : List Wall) (a c : ℝ) :=
  Control.ledger (mesh r f) (loads r f) ws a c

theorem balance (h : Sample r ws a c) :
    let m := ledger r f ws a c
    Flow.Distribution (mesh r f) (loads r f) (cell (slab a c ws)) ∧
    (∀ n k, net (mesh r f) (Flow.flux n k) (slab a c ws) (fun _ => 1) =
      account (Flow.source n k) (Flow.rhs (loads r f) n k) (mesh r f)
        (Control.unit (slab a c ws))) ∧
    Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip := by
  have h₁ := restricted (f := f) h.inside
  have h₂ := positive (f := f) (sees h)
  have h₃ := smooth r f
  exact ⟨Flow.distributional h₃ h₁,phase_flux h.compact h₃ h₁,
    closed h.time h.compact h₃ h₁ (measurable r f),h₂ 0,h₂ 1,h₂ 2,h₂ 3,h₂ 4⟩

def horizon (r : Rig) := solidTime r.d (r.material true)

theorem horizon_pos : 0 < horizon r := solid_time_pos _ _

theorem ellipticity (ht : 0 < x 0) (hT : x 0 < horizon r)
    (hy : 1 ≤ x 2) (hz : x 2 < 2) :
    x ∈ domain r.d ∧
    ∀ l, SolidStrong r.d (phase r true l) (speed r l) (stretchJ r l) r.o.ρ x hz := by
  obtain ⟨hw,hu,hd⟩ := both_traces r.d (r.material true) ht hT (zero_le_one.trans hy) hz
    r.o.rise (speed r false) (speed r true)
  rw [(r.fits true).r] at hd
  rw [(r.fits true).density] at hu hd
  exact ⟨hw,by intro l; cases l; exact hu; exact hd⟩

def chamber (r : Rig) (T : ℝ) :=
  box ![r.D*(T/2)-1,-1,-1] ![r.D*(T/2)+1,2,1] []

def station (r : Rig) (T Y : ℝ) : X := ![T/2,r.D*(T/2),Y,0]

theorem contains {T Y : ℝ} (hT : 0 < T) (hy : -1 < Y) (hz : Y < 2) :
    station r T Y ∈ cell (slab 0 T (chamber r T)) := by
  simp [chamber,slab,box,cell,after_eq,before_eq,station,hy,hz]
  linarith

theorem sample {T : ℝ} (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) :
    Sample r (chamber r T) 0 T := by
  refine ⟨hT,box_bounded _ _ _ _ _,?_,T/2,0,contains hT (by norm_num) (by norm_num)⟩
  intro z hz
  simp only [chamber,slab,box,cell,mem_inter_iff,after_eq,before_eq,mem_setOf_eq] at hz
  obtain ⟨h₁,h₂,_,_,_,h₃,_⟩ := hz
  exact ⟨h₁,(lt_div_iff₀' r.d.stiffness).mp (h₂.trans_le ht),h₃⟩

theorem complete_sample : Sample r (chamber r (horizon r)) 0 (horizon r) :=
  sample horizon_pos (min_le_left _ _)

theorem complete_physics (hx : x ∈ cell (slab 0 (horizon r) (chamber r (horizon r)))) :
    x ∈ domain r.d ∧ (∀ hz : x 2 < 2, 1 ≤ x 2 →
      ∀ l, SolidStrong r.d (phase r true l) (speed r l) (stretchJ r l) r.o.ρ x hz) := by
  have hs := complete_sample.inside hx
  have ht := (slab_domain _ _ _).subset hx
  refine ⟨hs,fun hz hy => ?_⟩
  exact (ellipticity x hs.1 ht.1.2 hy hz).2

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.restricted
#print axioms Kasumi.Impact.Atlas.Rail.sees
#print axioms Kasumi.Impact.Atlas.Rail.balance
#print axioms Kasumi.Impact.Atlas.Rail.horizon_pos
#print axioms Kasumi.Impact.Atlas.Rail.ellipticity
#print axioms Kasumi.Impact.Atlas.Rail.contains
#print axioms Kasumi.Impact.Atlas.Rail.sample
#print axioms Kasumi.Impact.Atlas.Rail.complete_sample
#print axioms Kasumi.Impact.Atlas.Rail.complete_physics
