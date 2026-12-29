import ImpactParticleContact
import ImpactMovingLaw

/-! Galilean translations of the same particle maps. All state selections
are made in the transported atlas, including the tie convention on sheets. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled Set
open Crossing (Profile)

variable (c : Vec) (p : ParticleData) (u : ℝ → Vec → Vec) (t : ℝ) (Y : Vec)

def boostPath : Vec := u t Y + t • c

def boostHomeo := (trackHomeo p t).trans (Homeomorph.addRight (t • c))

theorem boost_retrace :
    (boostHomeo c p t).symm Y = retrace p t (Y - t • c) := rfl

theorem boost_path_continuous :
    Continuous (fun w : ℝ × Vec => boostPath c (track p) w.1 w.2) ∧
    Continuous (fun w : ℝ × Vec => (boostHomeo c p w.1).symm w.2) := by
  refine ⟨(track_continuous p).add (continuous_fst.smul continuous_const),?_⟩
  simp only [boost_retrace]
  exact (retrace_continuous p).comp
    (continuous_fst.prodMk (continuous_snd.sub (continuous_fst.smul continuous_const)))

theorem boost_path_image (S : Set ℝ) :
    boostPath c (track p) t '' {Z : Vec | Z 1 ∈ S} = {x : Vec | x 1 - t * c 1 ∈ S} := by
  ext x
  constructor
  · rintro ⟨Z,hZ,rfl⟩
    change Z 1 + t * c 1 - t * c 1 ∈ S
    rwa [add_sub_cancel_right]
  intro hx
  refine ⟨retrace p t (x - t • c),hx,?_⟩
  rw [boostPath,track_retrace,sub_add_cancel]

theorem boost_path_pull :
    Boost.pull c (chartPoint t (boostPath c u t Y)) = chartPoint t (u t Y) := by
  funext k
  cases k using Fin.cases with
  | zero => exact Boost.pull_time _ _
  | succ i =>
    rw [Boost.pull_space]
    have hs (v : Vec) : chartPoint t v i.succ = v i := by fin_cases i <;> rfl
    rw [hs,hs]
    change u t Y i + t * c i - c i * t = u t Y i
    rw [mul_comm t,add_sub_cancel_right]

theorem boost_path_time : HasDerivAt (fun s : ℝ => s • c) c t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const c

theorem boost_jet {B : Body} {ρ₀ : ℝ} {F : Mat} (h : ParticleJet u t Y B ρ₀ F) :
    ParticleJet (boostPath c u) t Y (Boost.body c B) ρ₀ F := by
  obtain ⟨L,hL,he⟩ := h.gradient
  refine ⟨?_,⟨L,hL.add_const (t • c),he⟩,h.orientation,?_⟩
  · simp only [Boost.body,boost_path_pull]
    exact h.velocity.add (boost_path_time c t)
  simp only [Boost.body,Function.comp_apply,boost_path_pull]
  exact h.mass

theorem boost_jump {l q : Vec} (h : ParticleJump u t Y l q) :
    ParticleJump (boostPath c u) t Y (l + c) (q + c) := by
  have hl : HasDerivWithinAt (fun s => boostPath c u s Y) (l + c) (Iic t) t :=
    h.left.add (boost_path_time c t).hasDerivWithinAt
  have hr : HasDerivWithinAt (fun s => boostPath c u s Y) (q + c) (Ici t) t :=
    h.right.add (boost_path_time c t).hasDerivWithinAt
  have hd : (q + c) 0 < (l + c) 0 := add_lt_add_right h.drop _
  refine ⟨hl,hr,hd,split_derivatives hl hr fun e => hd.ne' (congrFun e 0),?_⟩
  intro hD
  apply h.crease
  simpa only [boostPath,add_sub_cancel_right] using hD.sub_const (t • c)

variable (r : Rig) (f : Profile) (b i : Bool)

theorem particle_spatial : Boost.Spatial (mesh r f) := by
  simp +decide [mesh,stack,top,Boost.Spatial,Curved.shock,plane,Curved.wall]

theorem boost_path_selection :
    select (Boost.mesh c (mesh r f)) (chartPoint t (boostPath c u t Y)) =
      Boost.state c (select (mesh r f) (chartPoint t (u t Y))) := by
  rw [Boost.select_mesh c (particle_spatial r f),boost_path_pull]

theorem boost_particle (hy : Y 1 ∈ layerBand b) (h : Y 0 + r.o.speed * t ≠ 0) :
    let w := boostPath c (particle r b i)
    let x := chartPoint t (w t Y)
    let B := (select (Boost.mesh c (mesh r f)) x).phase i
    ParticleJet w t Y B r.o.ρ (B.F x) := by
  dsimp only
  rw [boost_path_selection]
  have hv := boost_jet c (particle r b i) t Y (particle_kinematics r f b i t Y hy h)
  simp only [Boost.state,Boost.body,Function.comp_apply,boost_path_pull]
  exact hv

theorem boost_gas_particle (hy : Y 1 ≤ 0) (h : Y 0 + r.p.M * f.u (Y 1) * t ≠ 0) :
    let w := boostPath c (gasParticle r f)
    let x := chartPoint t (w t Y)
    let B := (select (Boost.mesh c (mesh r f)) x).phase i
    ParticleJet w t Y B (1 / f.u (Y 1) ^ 2) (gasTensor r f i (gasSide r f t Y) (Boost.pull c x)) := by
  dsimp only
  rw [boost_path_selection,boost_path_pull]
  exact boost_jet c (gasParticle r f) t Y (gas_particle_kinematics r f i t Y hy h)

theorem boost_particle_law :
    let M := Boost.mesh c (mesh r f)
    let J := Boost.loads c (loads r f)
    let A := Boost.pull c ⁻¹' domain r.d
    Flow.CoupledLaw M J A ∧ Flow.Distribution M J A :=
  ⟨Boost.coupled c (particle_spatial r f) (law r f),
   Boost.distribution c (particle_spatial r f) (smooth r f) (law r f)⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.boost_retrace
#print axioms Kasumi.Impact.Atlas.Rail.boost_path_continuous
#print axioms Kasumi.Impact.Atlas.Rail.boost_path_image
#print axioms Kasumi.Impact.Atlas.Rail.boost_path_pull
#print axioms Kasumi.Impact.Atlas.Rail.boost_path_time
#print axioms Kasumi.Impact.Atlas.Rail.boost_jet
#print axioms Kasumi.Impact.Atlas.Rail.boost_jump
#print axioms Kasumi.Impact.Atlas.Rail.particle_spatial
#print axioms Kasumi.Impact.Atlas.Rail.boost_path_selection
#print axioms Kasumi.Impact.Atlas.Rail.boost_particle
#print axioms Kasumi.Impact.Atlas.Rail.boost_gas_particle
#print axioms Kasumi.Impact.Atlas.Rail.boost_particle_law
