import ImpactGridBoxAdaptive

/-!
Exact rounding to integer multiples of a positive rational unit. A half-unit
width places the reading in the span of just two adjacent candidates. One
comparison at their midpoint suffices, including for negative ties.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket

def midpointAt (u : ℚ) (i : ℤ) : ℚ := ((i:ℚ)+1/2)*u

def chooseIndex (i : ℤ) : Ordering → ℤ
  | .lt => i
  | .eq => if i % 2 = 0 then i else i+1
  | .gt => i+1

structure Nearest (x : ℝ) (u : ℚ) (i : ℤ) : Prop where
  close : |x - (i:ℝ)*u| ≤ (u:ℝ)/2
  even : |x - (i:ℝ)*u| = (u:ℝ)/2 → i % 2 = 0

variable {u : ℚ} {x : ℝ} {i j : ℤ}

theorem strict_nearest (h : |x - (i:ℝ)*u| < (u:ℝ)/2) : Nearest x u i :=
  ⟨h.le,fun he => (h.ne he).elim⟩

theorem choose_nearest {v : Ordering} (hu : 0 < u)
    (hl : (i:ℝ)*u ≤ x) (hr : x < ((i:ℝ)+3/2)*u)
    (hc : Compares x (midpointAt u i) v) :
    Nearest x u (chooseIndex i v) := by
  have hp : (0:ℝ) < u := Rat.cast_pos.mpr hu
  have hm : (midpointAt u i : ℝ) = ((i:ℝ)+1/2)*u := by simp [midpointAt]
  cases v <;> simp only [Compares,hm,chooseIndex] at hc ⊢
  · exact strict_nearest (abs_lt.mpr ⟨by linarith only [hl,hp], by linarith only [hc]⟩)
  · split
    · rename_i he
      exact ⟨abs_le.mpr ⟨by linarith only [hc,hp],by linarith only [hc]⟩, fun _ => he⟩
    refine ⟨abs_le.mpr ?_,fun _ => by omega⟩
    push_cast
    constructor <;> linarith only [hc,hp]
  refine strict_nearest (abs_lt.mpr ?_)
  push_cast
  constructor <;> linarith only [hc,hr]

theorem nearest_exclusive (hu : 0 < u) (hi : Nearest x u i) (hj : Nearest x u j) :
    ¬i < j := by
  intro h
  have hp : (0:ℝ) < u := Rat.cast_pos.mpr hu
  have h₁ := (abs_le.mp hi.close).2
  have h₂ := (abs_le.mp hj.close).1
  have he : j = i+1 := by
    by_contra hn
    have hh : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j from by omega)
    linarith only [h₁,h₂,hp,mul_le_mul_of_nonneg_right hh hp.le]
  subst j
  push_cast at h₂
  have h₃ := hi.even (le_antisymm hi.close
    ((show (u:ℝ)/2 ≤ x-(i:ℝ)*u by linarith only [h₂]).trans (le_abs_self _)))
  have h₄ := hj.even (le_antisymm hj.close
    ((show (u:ℝ)/2 ≤ -(x-((i+1:ℤ):ℝ)*u) by push_cast; linarith only [h₁]).trans
      (neg_le_abs _)))
  omega

theorem nearest_unique (hu : 0 < u) (hi : Nearest x u i) (hj : Nearest x u j) : i = j :=
  le_antisymm (le_of_not_gt (nearest_exclusive hu hj hi))
    (le_of_not_gt (nearest_exclusive hu hi hj))

/-- Left candidate from a single enclosure of width at most half a unit. -/
def anchor (r : Request) (o : Reading) (u : ℚ) : ℤ :=
  let p := requiredBits (u/2) r.T r.U r.grid
  ⌊(enclosure r o p).lo / u⌋

theorem anchor_span (r : Request) (o : Reading) (hu : 0 < u) :
    let i := anchor r o u
    (i:ℝ)*u ≤ reading r o ∧ reading r o < ((i:ℝ)+3/2)*u := by
  let p := requiredBits (u/2) r.T r.U r.grid
  let a := enclosure r o p
  intro i
  have hh : Holds a (reading r o) := reading_holds r o p
  have hw : width a ≤ u/2 := reading_width r o (half_pos hu) (le_refl p)
  have hl : (i:ℚ)*u ≤ a.lo := (le_div_iff₀ hu).mp (Int.floor_le _)
  have hr : a.hi < ((i:ℚ)+3/2)*u := by
    have ht : a.lo < ((i:ℚ)+1)*u := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one _)
    unfold width at hw
    linarith only [ht,hw]
  have he : (a.hi:ℝ) < (↑(((i:ℚ)+3/2)*u):ℝ) := Rat.cast_lt.mpr hr
  exact ⟨le_trans (by exact_mod_cast hl) hh.1,lt_of_le_of_lt hh.2 (by simpa using he)⟩

/-- Integer index of the nearest multiple of a positive unit, ties to even. -/
def nearest (r : Request) (o : Reading) (u : ℚ) : ℤ :=
  let i := anchor r o u
  chooseIndex i (resolve r o (midpointAt u i)).order

theorem nearest_spec (r : Request) (o : Reading) (hu : 0 < u) :
    Nearest (reading r o) u (nearest r o u) := by
  obtain ⟨hl,hr⟩ := anchor_span r o hu
  exact choose_nearest hu hl hr (resolve_correct r o _)

theorem nearest_iff (r : Request) (o : Reading) (hu : 0 < u) (z : ℤ) :
    nearest r o u = z ↔ Nearest (reading r o) u z :=
  ⟨fun h => h ▸ nearest_spec r o hu,nearest_unique hu (nearest_spec r o hu)⟩

def confirmsIndex (r : Request) (o : Reading) (u : ℚ) (z : ℤ) (v : Decision) : Bool :=
  let i := anchor r o u
  decide (chooseIndex i v.order = z) && confirms r o (midpointAt u i) v

theorem index_transcript (r : Request) (o : Reading) (u : ℚ) (z : ℤ) :
    (∃ v, confirmsIndex r o u z v = true) ↔ nearest r o u = z := by
  constructor
  · rintro ⟨v,hv⟩
    simp only [confirmsIndex,Bool.and_eq_true,decide_eq_true_eq,confirms_iff] at hv
    rw [nearest,hv.2]
    exact hv.1
  intro h
  refine ⟨resolve r o (midpointAt u (anchor r o u)),?_⟩
  simp only [confirmsIndex,Bool.and_eq_true,decide_eq_true_eq,confirms_iff]
  exact ⟨h,trivial⟩

def decimalUnit (d : ℤ) : ℚ := (10:ℚ)^(-d)

/-- Decimal index in units of 10^(-d). Negative d selects tens, hundreds and beyond. -/
def digits (r : Request) (o : Reading) (d : ℤ) := nearest r o (decimalUnit d)

theorem digits_from {r : Request} {o : Reading} {d z : ℤ} (v : Decision)
    (h : confirmsIndex r o (decimalUnit d) z v = true) : digits r o d = z :=
  (index_transcript _ _ _ _).mp ⟨v,h⟩

theorem digits_spec (r : Request) (o : Reading) (d z : ℤ) :
    digits r o d = z ↔ Nearest (reading r o) (decimalUnit d) z :=
  nearest_iff r o (by unfold decimalUnit; positivity) z

theorem confirmsIndex_iff (r : Request) (o : Reading) (hu : 0 < u) (z : ℤ) :
    (∃ v, confirmsIndex r o u z v = true) ↔ Nearest (reading r o) u z :=
  (index_transcript r o u z).trans (nearest_iff r o hu z)

theorem irrational_close (hx : Irrational x) (h : Nearest x u i) :
    |x - (i:ℝ)*u| < (u:ℝ)/2 := by
  refine lt_of_le_of_ne h.close ?_
  intro he
  rcases le_total 0 (x - (i:ℝ)*u) with hp|hp
  · rw [abs_of_nonneg hp] at he
    apply hx.ne_rat ((i:ℚ)*u+u/2)
    push_cast
    linarith only [he]
  rw [abs_of_nonpos hp] at he
  apply hx.ne_rat ((i:ℚ)*u-u/2)
  push_cast
  linarith only [he]

theorem material_digits {z : Atlas.Rail.AppMaterial.Inputs}
    (e : Atlas.Rail.AppMaterial.Legal z) (ht : z.duration ≤ 100) (g : Design.Grid) (d : ℤ) :
    let i := digits (materialRequest e ht g) .probe d
    |SurveyApp.output e g - (i:ℝ)*decimalUnit d| < (decimalUnit d:ℝ)/2 := by
  intro i
  have h := (digits_spec (materialRequest e ht g) .probe d i).mp rfl
  rw [material_reading] at h
  exact irrational_close (output_transcendental e g).irrational h

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.strict_nearest
#print axioms Kasumi.Impact.Port.GridBox.choose_nearest
#print axioms Kasumi.Impact.Port.GridBox.nearest_exclusive
#print axioms Kasumi.Impact.Port.GridBox.nearest_unique
#print axioms Kasumi.Impact.Port.GridBox.anchor_span
#print axioms Kasumi.Impact.Port.GridBox.nearest_spec
#print axioms Kasumi.Impact.Port.GridBox.nearest_iff
#print axioms Kasumi.Impact.Port.GridBox.index_transcript
#print axioms Kasumi.Impact.Port.GridBox.digits_from
#print axioms Kasumi.Impact.Port.GridBox.digits_spec
#print axioms Kasumi.Impact.Port.GridBox.confirmsIndex_iff
#print axioms Kasumi.Impact.Port.GridBox.irrational_close
#print axioms Kasumi.Impact.Port.GridBox.material_digits
