import ImpactWindowMaterial

/-! The same strictly positive mixed margin works for every opposite trace, reconstruction and admissible time. The energy is the one stored in the new solid. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

variable (h : MaterialConditions r k₀ S)
include h

variable {x : X} (hx : x ∈ domain r.d) (hy : 1 ≤ x 2)
include hx hy

theorem line_response (j i : Bool) (ρ₀ : ℝ) (u : Interface.Caloric) (s : ℝ)
    (a b : Vec) (z : ℝ) :
    Reinforced.secondVariation (twinBody r S j i) x ρ₀ u s a b z =
      Reinforced.secondVariation ((Reinforced.layers r k₀ j).phase i) x ρ₀ u s a b z :=
  Reinforced.second_germ (A := twinBody r S j i)
    (B := (Reinforced.layers r k₀ j).phase i) (x := x)
    rfl (h.germ x hx hy j) ρ₀ u s a b z

theorem coercive (j i : Bool) {u : Interface.Caloric}
    (hg : Interface.Germ.Agrees (thermalEOS (phase r true j).g (factor_pos i x hx.2.2))
      u (phase r true j).ρ⁻¹ (entropy (phase r true j) (factor i x))) :
    Reinforced.Elliptic (twinBody r S j i) x r.o.ρ u
      (entropy (phase r true j) (factor i x)) (mixedMargin r) := by
  intro a b z
  rw [line_response h hx hy]
  exact Reinforced.elliptic j i h.large hx (zero_le_one.trans hy) hg a b z

def rankTest (r : Rig) (S : Material) (v : Models r)
    (j i : Bool) (x : X) (h₂ : x 2 < 2) (a b : Vec) (z : ℝ) :=
  Reinforced.secondVariation (twinBody r S j i) x r.o.ρ (lawFor v (factor_pos i x h₂))
    (entropy (phase r true j) (factor i x)) a b z

theorem mixed (v : Models r) (j i : Bool) (a b : Vec) (z : ℝ) :
    mixedMargin r * (dot a a * dot b b + z^2) ≤ rankTest r S v j i x hx.2.2 a b z :=
  coercive h hx hy j i (at_phase v j _) a b z

theorem positive (v : Models r) (j i : Bool) (a b : Vec) (z : ℝ)
    (hn : (a ≠ 0 ∧ b ≠ 0) ∨ z ≠ 0) :
    0 < rankTest r S v j i x hx.2.2 a b z :=
  Reinforced.elliptic_strict (Reinforced.mixed_margin_pos r)
    (coercive h hx hy j i (at_phase v j _)) a b z hn

theorem stiffness (v : Models r) (j i : Bool) :
    rankTest r S v j i x hx.2.2 Reinforced.polarization Reinforced.direction 0 = 2*k₀*r.d.k := by
  rw [rankTest,line_response h hx hy,Reinforced.stiffness_thermal]

omit h hy in
theorem same_second (v u : Models r) (j i : Bool) (a b : Vec) (z : ℝ) :
    rankTest r S v j i x hx.2.2 a b z = rankTest r S u j i x hx.2.2 a b z := by
  have hv (w : Models r) := at_phase w j (factor_pos i x hx.2.2)
  have he := hv v
  have he' := hv u
  rw [←standard_volume (x := x) j i] at he he'
  exact (Interface.Germ.rank_second he S.W a b z).trans
    (Interface.Germ.rank_second he' S.W a b z).symm

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.line_response
#print axioms Kasumi.Impact.Atlas.Rail.Window.coercive
#print axioms Kasumi.Impact.Atlas.Rail.Window.mixed
#print axioms Kasumi.Impact.Atlas.Rail.Window.positive
#print axioms Kasumi.Impact.Atlas.Rail.Window.stiffness
#print axioms Kasumi.Impact.Atlas.Rail.Window.same_second
