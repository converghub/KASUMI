import ImpactReinforcedTwin
import ImpactReinforcedProbe

/-! Every twin has the same deformations and thermal fields, but
its mechanical second variation on both shock traces is the one
specified by the larger weight. These facts use the actual new
stored energy rather than an auxiliary inequality. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig phase angle stretchJ tilt thermalEOS factor entropy)
open Crossing (Profile)
open Interface.Germ (Agrees rankEnergy)

variable {r : Rig} {w : ℝ} {S : Material}

theorem line_near (F : Mat) (a b : Vec) :
    Tendsto (CrystalStability.variation F a b) (𝓝 0) (𝓝 F) := by
  have hc : Continuous (CrystalStability.variation F a b) := by
    exact continuous_pi fun _ => continuous_pi fun _ =>
      continuous_const.add (continuous_id.mul continuous_const)
  have h₀ : CrystalStability.variation F a b 0 = F := by
    funext i j
    simp [CrystalStability.variation]
  simpa only [h₀] using hc.tendsto (0:ℝ)

theorem second_germ {A B : Body} {x : X} (hF : A.F x = B.F x)
    (h : A.W =ᶠ[𝓝 (A.F x)] B.W) (ρ₀ : ℝ) (u : Interface.Caloric) (s : ℝ) (a b : Vec) (c : ℝ) :
    secondVariation A x ρ₀ u s a b c = secondVariation B x ρ₀ u s a b c := by
  have he : rankEnergy A.W ρ₀⁻¹ u (A.F x) s a b c =ᶠ[𝓝 0]
      rankEnergy B.W ρ₀⁻¹ u (B.F x) s a b c := by
    rw [←hF]
    filter_upwards [h.comp_tendsto (line_near (A.F x) a b)] with t ht
    exact congrArg (· + _) ht
  exact he.deriv.deriv_eq

theorem twin_fits (h : Twin r w S) (l j : Bool) : Fits S (Rail.layers r l j) := by
  intro i hs x
  have hx := h.first (Rail.tilt (stretchJ r j) (angle r.d x)) (discrepancy_zero _ _ _)
  obtain ⟨h₁,h₂⟩ := layer_fits r (weight r) l j i hs x
  exact ⟨(congrArg Prod.fst hx).trans h₁,(congrArg Prod.snd hx).trans h₂⟩

theorem twin_rail (h : Twin r w S) (f : Profile) : Every (Fits S) (Rail.mesh r f) :=
  Rail.regions r f (fun _ _ he => False.elim (Bool.false_ne_true he)) (twin_fits h)

theorem twin_rim (h : Twin r w S) (f : Profile) (c : Rim.Arc) :
    Every (Fits S) (Rim.mesh r f c) :=
  Rim.extend r f c (twin_rail h f) (fun _ _ he => False.elim (Bool.false_ne_true he))

variable {x : X}

theorem tilt_germ (h : Twin r w S) (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) (j : Bool) :
    S.W =ᶠ[𝓝 (tilt (stretchJ r j) (angle r.d x))] (material r w).W :=
  h.germ _ (discrepancy_zero _ _ _) (interior_tilt r (Rail.stretch_pos _ _)
    (phase_stretch r j).2 (Rail.Armour.angle_bound _ hx (zero_le_one.trans hy)))

def twinBody (r : Rig) (S : Material) (j i : Bool) :=
  (state S (Rail.layers r true j)).phase i

theorem twin_response (h : Twin r w S) (hx : x ∈ Rail.domain r.d)
    (hy : 1 ≤ x 2) (j i : Bool) (ρ₀ : ℝ) (u : Interface.Caloric) (s : ℝ)
    (a b : Vec) (c : ℝ) :
    secondVariation (twinBody r S j i) x ρ₀ u s a b c =
      secondVariation ((layers r w j).phase i) x ρ₀ u s a b c :=
  second_germ (A := twinBody r S j i) (B := (layers r w j).phase i) (x := x)
    rfl (tilt_germ h hx hy j) ρ₀ u s a b c

theorem twin_elliptic (h : Twin r w S) (hx : x ∈ Rail.domain r.d) (hy : 1 ≤ x 2) (j i : Bool)
    {u : Interface.Caloric}
    (hu : Agrees (thermalEOS (phase r true j).g (Rail.factor_pos i x hx.2.2)) u
      (phase r true j).ρ⁻¹ (entropy (phase r true j) (factor i x))) :
    Elliptic (twinBody r S j i) x r.o.ρ u (entropy (phase r true j) (factor i x))
      (mixedMargin r) := by
  intro a b c
  rw [twin_response h hx hy]
  exact elliptic j i h.lower hx (zero_le_one.trans hy) hu a b c

theorem twin_stiffness (h : Twin r w S) (hx : x ∈ Rail.domain r.d)
    (hy : 1 ≤ x 2) (j i : Bool) : stiffness (twinBody r S j i) x = 2*w*r.d.k := by
  have he : (fun t => S.W (testShear (tilt (stretchJ r j) (angle r.d x)) t)) =ᶠ[𝓝 0]
      (fun t => (material r w).W (testShear (tilt (stretchJ r j) (angle r.d x)) t)) :=
    (tilt_germ h hx hy j).comp_tendsto (line_near _ polarization direction)
  exact he.deriv.deriv_eq.trans (shear_second _ _ _ _)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.line_near
#print axioms Kasumi.Impact.Atlas.Reinforced.second_germ
#print axioms Kasumi.Impact.Atlas.Reinforced.twin_fits
#print axioms Kasumi.Impact.Atlas.Reinforced.twin_rail
#print axioms Kasumi.Impact.Atlas.Reinforced.twin_rim
#print axioms Kasumi.Impact.Atlas.Reinforced.tilt_germ
#print axioms Kasumi.Impact.Atlas.Reinforced.twin_response
#print axioms Kasumi.Impact.Atlas.Reinforced.twin_elliptic
#print axioms Kasumi.Impact.Atlas.Reinforced.twin_stiffness
