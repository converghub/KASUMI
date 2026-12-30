import ImpactOpticsExperiment

/-! If the initial relative amplitude is known, the drag heat is exact. The two shear contributions to the time row therefore require no reduction in step size. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

open Design (Grid)
open Filter


theorem fixed_guard {x : Heat} (hc : ∀ i, |x i| ≤ B) (hd : x 1 = 0) : guard x B := by
  have h := (abs_nonneg _).trans (hc 0)
  refine ⟨hc,?_⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hc 2)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hc 3)
  rw [combo,hd,abs_le]
  constructor <;> linarith only [h,h₁,h₂,h₃,h₄]

def Calibrated (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (F : ℝ → (View c p a b → ℝ) → Grid → EightVector) (B : ℝ) :=
  ∀ d : Grid, Port.calibrated r f c v p T a b ε (target c v T a b d.m d.n d.j)
    (fun u y => F u y d) B

def withAmplitude (hp : 0 < p) (hb : Band c a b) (T : ℝ) (u : ℝ) (y : View c p a b → ℝ) :=
  synthesize T (fromFour v hp hb T u y)

theorem simultaneous_four (hp : 0 < p) (hb : Band c a b) :
    Calibrated r f c v p T a b ε (withAmplitude v hp hb T) ((1+2/p)*ε) := by
  intro d q g hq y hy i
  have h := hq.admissible
  have ht := h.duration.le.trans (min_le_left _ _)
  rw [target,band_lift g v h.fixed hb h.start ht d.layers d.steps,
    ←four_heat g v hp hb h.fixed h.start ht]
  let L := projection (meshStep T d.n) d.m d.n d.j
  let F := fromFour v hp hb T (amplitude q a b)
  change |(L (F y)-L (F (scan q g c p T a b))) i| ≤ _
  rw [←map_sub]
  apply propagate (div_pos h.start (Nat.cast_pos.mpr d.steps)) d.layers d.steps d.j
  apply fixed_guard
  · exact calibrated_stability hp (fun j => hy (fourth v hp hb j))
  simp only [F,Pi.sub_apply,fromFour,invariant_drag,sub_self]

theorem calibrated_lower (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ d : Grid, ∀ F B,
      Port.calibrated r f c v p T a b ε (target c v T a b d.m d.n d.j) F B →
        (1+2/p)*ε ≤ B := by
  obtain ⟨δ,hδ,h⟩ := solver_lower f v hp hr hb
  refine ⟨δ,hδ,fun ε he d F B hf => ?_⟩
  obtain ⟨G,hg⟩ := shift_known (to_control (r:=r) (T:=T) f v hb d.layers d.steps d.j)
    (accurate_trim hr.start d.steps) ⟨F,hf⟩
  exact h ε he d.n (unitStop T d.n) G B hg

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.fixed_guard
#print axioms Kasumi.Impact.Port.Optics.simultaneous_four
#print axioms Kasumi.Impact.Port.Optics.calibrated_lower
