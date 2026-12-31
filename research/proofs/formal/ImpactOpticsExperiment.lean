import ImpactOpticsSequence
import ImpactPortPrice

/-! One and the same set of wall measurements and heat estimate serve every grid. Competitors may access any frame and any transverse subband of the allowed size. -/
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


def view (hn : Fits n) (hp : 0 < p) (hb : Band c a b) (i : Fin 5) :
    CappedView c p a b :=
  ⟨⟨optics hn hp i,v,a,b,hb,le_rfl,admissible hn hp i 1⟩,admissible hn hp i⟩

def synthesize (T : ℝ) (x : Heat) (d : Grid) :=
  lift (meshStep T d.n) d.m d.n d.j x

def reconstruct (hn : Fits n) (hp : 0 < p) (hb : Band c a b)
    (y : CappedView c p a b → ℝ) :=
  recoverHeat (adjusted (original n) (addon n) p) p (y ∘ view v hn hp hb)

def reconstructLong (hp : 0 < p) (hb : Band c a b) (y : CappedView c p a b → ℝ) :=
  longHeat p (fun k => y ∘ view v (deep k) hp hb)

def Simultaneous (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (G : (CappedView c p a b → ℝ) → Grid → EightVector) (B : ℝ) :=
  ∀ d : Grid, uniform r f c v p T a b ε (target c v T a b d.m d.n d.j)
    (fun y => G y d) B

theorem physical (hn : Fits n) (hp : 0 < p) (hb : Band c a b) (hr : InteriorRun r c T)
    (i : Fin 5) :
    cappedScan r f c p T a b (view v hn hp hb i) =
      lensDesign c (optics hn hp) (physicalChannels (report r f c v T a b)) i := by
  change thermalRead (optics hn hp i) r f c v T a b = _
  rw [shape_response f v _ hr.fixed hb hr.start (hr.duration.le.trans (min_le_left _ _))]
  rfl

theorem simultaneous_long (hp : 0 < p) (hb : Band c a b) :
    Simultaneous r f c v p T a b ε (synthesize T ∘ reconstructLong v hp hb) (globalFloor p*ε) := by
  intro d q g hq y hy i
  have h := hq.admissible
  rw [target,band_lift g v h.fixed hb h.start (h.duration.le.trans (min_le_left _ _))
    d.layers d.steps]
  apply long_bound hp h.start (c:=c) (z:=fun k => y ∘ view v (deep k) hp hb) _ d i
  intro k j
  rw [←physical g v (deep k) hp hb h j]
  exact hy _

theorem simultaneous_five (hp : 0 < p) (hb : Band c a b) (hn : Fits n)
    {R : ℝ} (hs : safeRows (sequence n) R) :
    Simultaneous r f c v p T a b ε (synthesize T ∘ reconstruct v hn hp hb)
      (max (p+2) R/p*ε) := by
  intro d q g hq y hy i
  have h := hq.admissible
  rw [target,band_lift g v h.fixed hb h.start (h.duration.le.trans (min_le_left _ _))
    d.layers d.steps]
  apply device_risk hp h.start hn hs (c:=c) (y:=y ∘ view v hn hp hb) _ d i
  intro j
  rw [←physical g v hn hp hb h j]
  exact hy _

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.physical
#print axioms Kasumi.Impact.Port.Optics.simultaneous_long
#print axioms Kasumi.Impact.Port.Optics.simultaneous_five
