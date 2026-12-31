import ImpactDesignUniform

/-! Relate every coordinate to its defining observable on a physical arc. Only the first two chambers and three increments enter the finite design. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

variable {t s : ℝ}

def heatOf (a b : ℝ) (w : Case r f c v T) : Heat :=
  physicalChannels (report w.val.1 w.val.2 c v T a b)

def record (hp : 0 < p) (a b : ℝ) (w : Case r f c v T) : Channel → ℝ
  | .flat => LensExact.readings LensExact.broad_legal hp w.val.1 w.val.2 c v T a b 0
  | .wide => LensExact.readings LensExact.broad_legal hp w.val.1 w.val.2 c v T a b 1
  | .output d => read w.val.1 T a b d.m d.n d.j

def full (a b : ℝ) (w : Case r f c v T) (d : Grid) :=
  answer f v a b d.m d.n d.j w

theorem matched_full (hb : Band c a b) (w : Case r f c v T) (d : Grid) :
    full f v a b w d =
      lift (meshStep T d.n) d.m d.n d.j (heatOf f v a b w) := by
  have h := w.property.admissible
  exact band_lift _ v h.fixed hb h.start (h.duration.le.trans (min_le_left _ _))
    d.layers d.steps _

theorem matched_record (hp : 0 < p) (hb : Band c a b) (w : Case r f c v T) :
    record f v hp a b w = response T p (heatOf f v a b w) := by
  have h := w.property.admissible
  have he := h.duration.le.trans (min_le_left _ _)
  have hm := device_eq w.val.2 v hp h.fixed hb h.start he Nat.one_pos Nat.one_pos 0
  funext i
  cases i with
  | flat => exact congrFun hm 0
  | wide => exact congrFun hm 1
  | output d =>
    rw [record,read_sum w.val.2 v h.fixed hb h.start he d.layers d.steps,
      band_lift w.val.2 v h.fixed hb h.start he d.layers d.steps,total]
    rfl

theorem ideal (hp : 0 < p) (hb : Band c a b) (w : Case r f c v T) :
    result T p (record f v hp a b w ∘ plan T) = full f v a b w := by
  rw [matched_record f v hp hb]
  funext d
  rw [matched_full f v hb]
  exact congrArg (lift (meshStep T d.n) d.m d.n d.j)
    (solve_system w.property.admissible.start hp (heatOf f v a b w))

def good {Q : Type} (g : Case r f c v T → Q → ℝ) (cost : Q → ℝ) (a b : ℝ)
    (F : (Q → ℝ) → Grid → EightVector) (B : ℝ) :=
  ∀ w y, (∀ i, |y i-g w i| ≤ cost i) →
    ∀ d i, |F y d i-full f v a b w d i| ≤ B

theorem finite_upper (hp : 0 < p) (hb : Band c a b) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    good (r:=r) (c:=c) (T:=T) f v (fun w => record f v hp a b w ∘ plan T)
      (charge t s ∘ plan T) a b (result T p) (ceiling p t s) := by
  intro w y hy d i
  rw [matched_full f v hb]
  simp only [Function.comp_apply,matched_record f v hp hb] at hy
  exact any_grid w.property.admissible.start hp ht hs hy d i

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.matched_full
#print axioms Kasumi.Impact.Port.Design.matched_record
#print axioms Kasumi.Impact.Port.Design.ideal
#print axioms Kasumi.Impact.Port.Design.finite_upper
