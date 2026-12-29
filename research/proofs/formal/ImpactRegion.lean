import ImpactAssemble

/-! The actual field on the fixed box and its single integral. Evaluating
a channel takes the selected physical branch at each point. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge MeasureTheory

namespace Row

def atPoint : Row → X → Body
  | .cell _ _ B, _ => B
  | .join L R _ _, z => if z 1 ≤ pos L.east (z 0) then L.atPoint z else R.atPoint z

end Row

def LocalIntegral (f : Body → Scalar) :=
  ∀ {a b l r B}, Panel a b l r B → IntegrableOn (f B) (region a b l r) volume

namespace Row

def addUp (f : Body → Scalar) (S : Row) (a b : ℝ) :=
  S.volume fun l r B => bulk a b l r (f B)

end Row

variable {a b : ℝ} {S : Row} {f : Body → Scalar}

namespace Row

theorem ordered (h : S.valid a b) : Ordered a b S.west S.east := by
  induction S with
  | cell l r B => exact Panel.ordered h
  | join L R c q p t =>
    rw [valid] at h
    intro z hz
    have e := p h.1 z hz
    rw [h.2.2.1] at e
    exact e.trans (t h.2.1 z hz)

theorem integral (h : S.valid a b) (hf : LocalIntegral f) :
    IntegrableOn (fun z => f (S.atPoint z) z) (region a b S.west S.east) MeasureTheory.volume ∧
    bulk a b S.west S.east (fun z => f (S.atPoint z) z) = S.addUp f a b := by
  induction S with
  | cell l r B => exact ⟨hf h,rfl⟩
  | join L R c q ihl ihr =>
    rw [valid] at h
    obtain ⟨hl,hr,e,_⟩ := h
    obtain ⟨il,pl⟩ := ihl hl
    obtain ⟨ir,pr⟩ := ihr hr
    have hR := ordered hr
    rw [←e] at ir pr hR
    change _ ∧ _ = L.addUp f a b + R.addUp f a b
    rw [←pl,←pr]
    refine Partition.merge_space (ordered hl) hR il ir ?_
    intro z
    rw [atPoint]
    split <;> rfl

end Row

namespace Window

def field {U : Stack} (w : Window U) (z : X) : Body :=
  if z 0 ≤ U.arrive then
    if z 0 ≤ 0 then w.before.atPoint z else w.during.atPoint z
  else w.after.atPoint z

end Window

variable {U : Stack} (w : Window U)

namespace Window

theorem ends :
    w.before.west = still w.left ∧ w.before.east = still w.right ∧
    w.during.west = still w.left ∧ w.during.east = still w.right ∧
    w.after.west = still w.left ∧ w.after.east = still w.right :=
  ⟨rfl,rfl,w.gas_ends.1,rfl,w.gas_ends.1,rfl⟩

def box := region w.start w.finish (still w.left) (still w.right)

theorem box_eq :
    w.box = Set.Icc ![w.start,w.left,0,0] ![w.finish,w.right,1,1] := by
  ext z
  simp only [box,region,Set.mem_setOf_eq,still_pos]
  constructor
  · rintro ⟨p,q,r,s⟩
    constructor <;> intro i <;> fin_cases i
    · exact p.1
    · exact q.1
    · exact r.1
    · exact s.1
    · exact p.2
    · exact q.2
    · exact r.2
    · exact s.2
  rintro ⟨p,q⟩
  exact ⟨⟨p 0,q 0⟩,⟨p 1,q 1⟩,⟨p 2,q 2⟩,⟨p 3,q 3⟩⟩

theorem integral (h : U.Oriented) (hf : LocalIntegral f) :
    IntegrableOn (fun z => f (w.field z) z) w.box volume ∧
    (∫ z in w.box, f (w.field z) z) = w.each (Row.addUp f) := by
  obtain ⟨l₀,r₀,l₁,r₁,l₂,r₂⟩ := w.ends
  obtain ⟨il,pl⟩ := Row.integral w.before_valid hf
  obtain ⟨im,pm⟩ := Row.integral w.during_valid hf
  obtain ⟨ir,pr⟩ := Row.integral (w.after_valid h) hf
  rw [l₀,r₀] at il pl
  rw [l₁,r₁] at im pm
  rw [l₂,r₂] at ir pr
  have ho (s t : ℝ) : Ordered s t (still w.left) (still w.right) := by
    intro z _
    rw [still_pos,still_pos]
    exact w.left_neg.le.trans (U.deep.le.trans w.right_gt.le)
  let k : Scalar := fun z => if z 0 ≤ 0 then f (w.before.atPoint z) z else f (w.during.atPoint z) z
  obtain ⟨it,pt⟩ := Partition.merge_time (k := k) w.early.le U.time_pos.le
    (ho _ _) (ho _ _) il im (fun _ => rfl)
  rw [each,←pl,←pm,←pr,←pt]
  refine Partition.merge_time (w.early.le.trans U.time_pos.le) w.late.le
    (ho _ _) (ho _ _) it ir ?_
  intro z
  unfold field k
  split_ifs <;> rfl

end Window

end Kasumi.Impact
#print axioms Kasumi.Impact.Row.ordered
#print axioms Kasumi.Impact.Row.integral
#print axioms Kasumi.Impact.Window.ends
#print axioms Kasumi.Impact.Window.box_eq
#print axioms Kasumi.Impact.Window.integral
