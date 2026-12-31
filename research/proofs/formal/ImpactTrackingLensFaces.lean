import ImpactTrackingLensEnergy

/-! Individual laboratory-wall readings. Preceding walls cut the test in reverse order. Subsequent walls use the directional visibility convention of the finite-volume flux theorem. -/
noncomputable section
namespace Kasumi.Impact.Atlas.TrackingLens
open Coupled MeasureTheory Set Filter PhaseAffine Control
open Cylinder
open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (g : Lens) (j : Bool)
variable {T L a b : ℝ}


open Reinforced (Material experiment)
open Rail.AppMaterial (tracking)

structure Cut where
  prior : List Wall
  wall : Wall
  later : List Wall

def clip (T : ℝ) : List Wall → Scalar
  | [] => {x : X | 0 < x 0 ∧ x 0 < T}.indicator (fun _ => 1)
  | w::ws => (site w).indicator (clip T ws)

def normalFlow (C : Flow.State Bool → Current) (p : Flow.Mesh Bool) (T : ℝ) (u : Cut) :=
  outgoing u.wall u.later p C (clip T u.prior)

def shifted (v : Vec) (u : Cut) : Cut :=
  ⟨Boost.walls v u.prior,Boost.wall v u.wall,Boost.walls v u.later⟩

def cuts (c : Arc) (L : ℝ) (k : Axis) (j : Bool) : Cut :=
  let a := lower 1 (-L)
  let b := upper 1 L
  let d := lower 2 (-2-c.R)
  let e := upper 2 2
  let u := lower 3 (-(c.R/2))
  let v := upper 3 (c.R/2)
  if k = 0 then
    if j then ⟨[a],b,[d,e,u,v]⟩ else ⟨[],a,[b,d,e,u,v]⟩
  else if k = 1 then
    if j then ⟨[d,b,a],e,[u,v]⟩ else ⟨[b,a],d,[e,u,v]⟩
  else
    if j then ⟨[u,e,d,b,a],v,[]⟩ else ⟨[e,d,b,a],u,[v]⟩

def panel (r : Rig) (f : Profile) (c : Arc) (S : Material) (L T : ℝ) (k : Axis) (j : Bool) :=
  normalFlow current (experiment r f c S) T (shifted (travel r) (cuts c L k j))

theorem clip_eq (T : ℝ) (ws : List Wall) :
    clip T ws = (cell ws).indicator ({x : X | 0 < x 0 ∧ x 0 < T}.indicator (fun _ => 1)) := by
  induction ws with
  | nil => simp [clip,cell]
  | cons w ws ih => rw [clip,ih,restrict_twice,inter_comm,cell]

theorem clip_shift (T : ℝ) {ws : List Wall} (hw : Boost.SpatialWalls ws) :
    clip T (Boost.walls (travel r) ws) = clip T ws ∘ Boost.pull (travel r) := by
  induction ws with
  | nil =>
    have h := Boost.restrict_pull (travel r) {x : X | 0 < x 0 ∧ x 0 < T} (fun _ => 1)
    rw [Boost.interval_pull] at h
    exact h
  | cons w ws ih =>
    obtain ⟨h₁,h₂⟩ := Boost.spatial_cons.mp hw
    change (site (Boost.wall (travel r) w)).indicator (clip T (Boost.walls (travel r) ws)) = _
    rw [Boost.site_wall _ h₁,ih h₂,Boost.restrict_pull]
    rfl

theorem transported {S : Material} (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))
    (C : Flow.State Bool → Current)
    (he : ∀ m, Reinforced.Fits S m → C (Reinforced.state S m) = C m)
    (hc : ∀ m, C (Boost.state (travel r) m) = Boost.carry (travel r) (C m))
    (T : ℝ) (u : Cut) (hw : u.wall.g.n ≠ 0) (ha : Boost.SpatialWalls u.prior)
    (hb : Boost.SpatialWalls u.later) :
    normalFlow C (experiment r f c S) T (shifted (travel r) u) =
      normalFlow C (Rim.mesh (rest r) f c) T u := by
  have hs := Boost.outgoing_mesh (travel r) (spatial (rest r) f c) hc
    hw hb (clip T u.prior)
  rw [rest_mesh] at hs
  unfold normalFlow shifted
  dsimp only
  rw [clip_shift r T ha,outgoing,experiment,Reinforced.wall_eq hp he]
  exact hs

theorem cut_spatial (L : ℝ) (k : Axis) :
    let u := cuts c L k j
    u.wall.g.n ≠ 0 ∧ Boost.SpatialWalls u.prior ∧ Boost.SpatialWalls u.later := by
  fin_cases k <;> cases j <;>
    simp +decide [cuts,Boost.spatial_cons,lower,upper,Control.plane,
      show Boost.SpatialWalls [] by simp [Boost.SpatialWalls]]

theorem panel_rest {S : Material} (hp : Every (Reinforced.Fits S) (Rim.mesh r f c))
    (L T : ℝ) (k : Axis) :
    panel r f c S L T k j = normalFlow current (Rim.mesh (rest r) f c) T (cuts c L k j) := by
  obtain ⟨hw,ha,hb⟩ := cut_spatial c j L k
  exact transported r f c hp current (fun _ _ => rfl) (Boost.current_state _) _ _ hw ha hb

theorem six_panels (S : Material) (L T q : ℝ) :
    let G := panel r f c S L T
    (Rail.Window.report r f c S (tracking r c L) 0 T q).exterior =
      G 0 false + (G 0 true + (G 1 false + (G 1 true + (G 2 false + G 2 true)))) := by
  change net (experiment r f c S) current (tracking r c L) (clip T []) = _
  simp only [tracking,Rail.AppMaterial.bounds,box,Boost.walls,List.map_cons,List.map_nil,net,add_zero]
  rfl

end Kasumi.Impact.Atlas.TrackingLens
#print axioms Kasumi.Impact.Atlas.TrackingLens.clip_eq
#print axioms Kasumi.Impact.Atlas.TrackingLens.clip_shift
#print axioms Kasumi.Impact.Atlas.TrackingLens.transported
#print axioms Kasumi.Impact.Atlas.TrackingLens.cut_spatial
#print axioms Kasumi.Impact.Atlas.TrackingLens.panel_rest
#print axioms Kasumi.Impact.Atlas.TrackingLens.six_panels
