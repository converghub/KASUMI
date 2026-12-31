import ImpactWindowRank

/-! Attach the thermal label, physical first jet and lower Hessian bound to the very branch selected by the material mesh. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

variable {x : X} (hx : x ∈ Rim.domain r c) (i : Bool)

theorem selected_state (r : Rig) (S : Material) (x : X) (hy : 1 < x 2) :
    select (experiment r f c S) x =
      Reinforced.state S (Rail.layers r true (Reinforced.sideIndex r x)) := by
  rw [Reinforced.experiment,Reinforced.select_mesh]
  simp only [Rim.mesh,Rim.stack,top,select,plane_level,sub_nonpos,
    if_neg hy.not_le,if_neg (zero_lt_one.trans hy).not_le,Reinforced.sideIndex]
  split <;> rfl

include hx

theorem selected_local (S : Material) (v : Models r) :
    LocalAgreement v c i (select (experiment r f c S) x) x ∧
      Verified v c i (select (experiment r f c S) x) x := by
  rw [Reinforced.experiment,Reinforced.select_mesh]
  exact ⟨every_select (every_local v f c i x) x,caloric v f c i x hx.1.2.2⟩

theorem selected_jets (S : Material) (v : Models r) :
    let m := select (experiment r f c S) x
    let u := (m.phase i).ρ x
    let s := Rim.specificEntropy r c i m x
    ∀ hh : 0 < Rim.thermalLabel i m x,
      ∀ᶠ p in 𝓝 (u⁻¹,s), ∀ n,
        iteratedFDeriv ℝ n (fun z : ℝ × ℝ => (actualLaw v c i m x hh).U z.1 z.2) p =
        iteratedFDeriv ℝ n
          (fun z : ℝ × ℝ => (thermalEOS (Rim.entropyEOS r c m) hh).U z.1 z.2) p :=
  fun hh => Interface.Germ.all_jets ((selected_local f c hx i S v).1 hh)

variable (h : MaterialConditions r k₀ S)
include h

theorem selected (v : Models r)
    (hs : ((select (experiment r f c S) x).phase i).solid = true) :
    let m := select (experiment r f c S) x
    let B := m.phase i
    let s := Rim.specificEntropy r c i m x
    B.W = S.W ∧ B.P = S.P ∧ B.ρ x * jac (B.F x) = r.o.ρ ∧
      ∃ hh : 0 < Rim.thermalLabel i m x,
        let u := actualLaw v c i m x hh
        Reinforced.Elliptic B x r.o.ρ u s (mixedMargin r) ∧
        Reinforced.secondVariation B x r.o.ρ u s Reinforced.polarization
          Reinforced.direction 0 = 2*k₀*r.d.k := by
  have hy := (Reinforced.experiment_solid f c r S x i).mp hs
  rw [selected_state f c r S x hy]
  let j := Reinforced.sideIndex r x
  refine ⟨rfl,rfl,?_,?_⟩
  · change (phase r true j).ρ * jac (tilt (stretchJ r j) (angle r.d x)) = _
    rw [tilt_jac,phase_density,phase_mass]
  dsimp only [actualLaw]
  simp only [if_pos (show ((Reinforced.state S (layers r true (Reinforced.sideIndex r x))).phase i).solid = true from rfl)]
  change ∃ hh : 0 < Rim.thermalLabel i (layers r true j) x,
    Reinforced.Elliptic (twinBody r S j i) x r.o.ρ (lawFor v hh)
    (Rim.specificEntropy r c i (layers r true j) x) (mixedMargin r) ∧
      Reinforced.secondVariation (twinBody r S j i) x r.o.ρ (lawFor v hh)
        (Rim.specificEntropy r c i (layers r true j) x) Reinforced.polarization
          Reinforced.direction 0 = 2*k₀*r.d.k
  rw [Rim.layer_entropy,(Rim.layer_data r c true i j x).2]
  exact ⟨factor_pos i x hx.1.2.2,coercive h hx.1 hy.le j i (at_phase v j _),
    stiffness h hx.1 hy.le v j i⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.selected_state
#print axioms Kasumi.Impact.Atlas.Rail.Window.selected_local
#print axioms Kasumi.Impact.Atlas.Rail.Window.selected_jets
#print axioms Kasumi.Impact.Atlas.Rail.Window.selected
