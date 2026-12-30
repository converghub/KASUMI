import ImpactPortBand

/-! A general change of reported variables on the leaves of a physical decision tree. The queries and their number are preserved. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

abbrev Target := Rig → Profile → EightVector

def trim (T : ℝ) (n : ℕ) (x : EightVector) :=
  liftHeat T n (unitStop T n n) (retain x)

def extend (T : ℝ) (m n j : ℕ) (x : EightVector) :=
  lift (meshStep T n) m n j (retain x)

def target (c : Arc) (v : Vec) (T a b : ℝ) (m n j : ℕ) : Target :=
  fun r f => budget r f c v T a b m n j

def control (c : Arc) (v : Vec) (T a b : ℝ) (n : ℕ) : Target :=
  fun r f => solveBook r f c v T a b n (unitStop T n)

def Recode (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T : ℝ) (A D : Target)
    (F : EightVector → EightVector) :=
  ∀ q g, Alternative r f c v T q g → F (A q g) = D q g

def Accurate (F : EightVector → EightVector) :=
  ∀ X Y : EightVector, ∀ e : ℝ, (∀ i, |X i-Y i| ≤ e) → ∀ i, |F X i-F Y i| ≤ e

def relabel {Q : Type} (F : EightVector → EightVector) :
    {l : ℕ} → Survey Q l → Survey Q l
  | _,.finish x => .finish (F x)
  | _,.ask d k => .ask d fun t => relabel F (k t)

theorem translated {Q : Type} (y : Q → ℝ) (F : EightVector → EightVector)
    (s : Survey Q l) : surveyRun y (relabel F s) = F (surveyRun y s) := by
  induction s with
  | finish => rfl
  | ask d k ih =>
    rw [relabel,surveyRun,surveyRun]
    exact ih _

theorem preserve_old (T : ℝ) (n : ℕ) (x : Channels) :
    retain (liftHeat T n (unitStop T n n) x) = x := by
  funext i
  fin_cases i <;> rfl

theorem from_control (hb : Band c a b) (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    Recode r f c v T (control c v T a b n) (target c v T a b m n j) (extend T m n j) := by
  intro q g h
  have hq := h.admissible
  have hd := hq.duration.le.trans (min_le_left _ _)
  rw [control,target,extend,
    (solver_book g v hq.fixed hb hq.start hd hn (normalized_stop hq.start hn).1).2,
    preserve_old,band_lift g v hq.fixed hb hq.start hd hm hn]

theorem to_control (hb : Band c a b) (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    Recode r f c v T (target c v T a b m n j) (control c v T a b n) (trim T n) := by
  intro q g h
  have hq := h.admissible
  have hd := hq.duration.le.trans (min_le_left _ _)
  rw [control,target,trim,band_lift g v hq.fixed hb hq.start hd hm hn,retained,
    (solver_book g v hq.fixed hb hq.start hd hn (normalized_stop hq.start hn).1).2]

theorem accurate_trim (hT : 0 < T) (hn : 0 < n) : Accurate (trim T n) := by
  obtain ⟨hw,hl⟩ := normalized_stop hT hn
  exact fun X Y _ hx => (lift_distance hT hn hl (hw.2 n le_rfl) _ _).mpr (forget hx)

theorem accurate_extend (hT : 0 < T) (hm : 0 < m) (hn : 0 < n)
    (hs : Safe (meshStep T n) m n) (j : ℕ) : Accurate (extend T m n j) :=
  fun _ _ _ hx => (isometric hm hn (div_pos hT (Nat.cast_pos.mpr hn)) hs j _ _).mpr (forget hx)

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.translated
#print axioms Kasumi.Impact.Port.preserve_old
#print axioms Kasumi.Impact.Port.from_control
#print axioms Kasumi.Impact.Port.to_control
#print axioms Kasumi.Impact.Port.accurate_trim
#print axioms Kasumi.Impact.Port.accurate_extend
