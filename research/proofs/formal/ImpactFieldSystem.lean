import ImpactLedger

/-! The two constituent selectors pick the same material at every
point. The selected branches satisfy the coupled bulk equations.
The equations here act on a branch, while the weak balance also
accounts for the jumps between branches. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

def field (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X) : Body :=
  if z 0 ≤ S.arrive then
    if z 0 ≤ 0 then (sheet d b i (waiting w)).atPoint z else (sheet d b i (crossing w)).atPoint z
  else (sheet d b i (coupled w)).atPoint z

def ribbonPair (d : Setup) (b : Bool) (z : X) : Ribbon → Mixture Bool
  | .gas R => mirror (R.atPoint z)
  | .liquid _ _ A u => bath d A u b
  | .solid _ _ A v => mirror (plate d A v b)
  | .join L R _ _ => if z 1 ≤ pos (sheet d b false L).east (z 0) then
      ribbonPair d b z L else ribbonPair d b z R

section
variable {a e : ℝ} {z : X} {d : Setup} {T : Ribbon}

theorem row_interior {R : Row} (h : R.valid a e) (ht : a < z 0)
    (hz : z ∈ region a e R.west R.east) : Interior (R.atPoint z) z := by
  induction R with
  | cell => exact Panel.in_region h z hz ht
  | join L R c q ihl ihr =>
    rw [Row.valid] at h
    rw [Row.atPoint]
    split
    · rename_i hl
      exact ihl h.1 ⟨hz.1,⟨hz.2.1.1,hl⟩,hz.2.2⟩
    rename_i hr
    rw [h.2.2.1] at hr
    exact ihr h.2.1 ⟨hz.1,⟨(lt_of_not_ge hr).le,hz.2.1.2⟩,hz.2.2⟩

theorem pair_system (h : Valid d a e T) (b : Bool) (ht : a < z 0)
    (hz : z ∈ region a e (sheet d b false T).west (sheet d b false T).east) :
    System (ribbonPair d b z T) z := by
  induction T with
  | gas R => exact mirror_system (row_interior h.1 ht hz).equations
  | liquid l r A u => exact bath_system d A u b z
  | solid l r A v => exact mirror_system (plate_equations d A h.2 b z)
  | join L R c q ihl ihr =>
    rw [Valid] at h
    rw [ribbonPair]
    split
    · rename_i hl
      exact ihl h.1 ⟨hz.1,⟨hz.2.1.1,hl⟩,hz.2.2⟩
    rename_i hr
    rw [(h.2.2 b false).1] at hr
    exact ihr h.2.1 ⟨hz.1,⟨(lt_of_not_ge hr).le,hz.2.1.2⟩,hz.2.2⟩

end

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (z : X)

theorem sheet_ends :
    (sheet d b i (waiting w)).west = still w.left ∧
    (sheet d b i (waiting w)).east = still w.right ∧
    (sheet d b i (crossing w)).west = still w.left ∧
    (sheet d b i (crossing w)).east = still w.right ∧
    (sheet d b i (coupled w)).west = still w.left ∧
    (sheet d b i (coupled w)).east = still w.right :=
  ⟨rfl,rfl,w.gas_ends.1,rfl,w.gas_ends.1,rfl⟩

theorem common_east (T : Ribbon) :
    (sheet d b false T).east = (sheet d b i T).east := by
  induction T with
  | gas | liquid | solid => rfl
  | join _ _ _ _ _ ih => exact ih

theorem pair_phase (T : Ribbon) :
    (ribbonPair d b z T).phase i = (sheet d b i T).atPoint z := by
  induction T with
  | gas | liquid | solid => rfl
  | join L R c q ihl ihr =>
    rw [ribbonPair,sheet,Row.atPoint,common_east d b i L]
    split
    · exact ihl
    exact ihr

def fieldPair (z : X) : Mixture Bool :=
  if z 0 ≤ S.arrive then
    if z 0 ≤ 0 then ribbonPair d b z (waiting w) else ribbonPair d b z (crossing w)
  else ribbonPair d b z (coupled w)

theorem field_phase :
    (fieldPair d w b z).phase i = field d w b i z := by
  unfold fieldPair field
  split_ifs <;> exact pair_phase d b i z _

theorem field_system (h : S.Oriented) (hn : Nonexpanding S) (hz : z ∈ w.box) :
    System (fieldPair d w b z) z := by
  obtain ⟨_,_,l₁,r₁,l₂,r₂⟩ := sheet_ends d w b false
  rw [fieldPair]
  split
  · rename_i ha
    split
    · simp only [ribbonPair,waiting,support,initialGas,Row.atPoint]
      split_ifs
      all_goals first
        | exact mirror_system ((S.gas.before_smooth S.gasSignal 0 0 S.gas_signal).interior z).equations
        | exact mirror_system ((S.gas.incoming_smooth S.f 0 0 S.smooth_f).interior z).equations
        | exact bath_system d S.liquid 0 b z
        | exact mirror_system (plate_equations d S.solid S.solid.speed b z)
    rename_i ht
    apply pair_system (crossing_valid d w) b (lt_of_not_ge ht)
    rw [l₁,r₁]
    exact ⟨⟨(lt_of_not_ge ht).le,ha⟩,hz.2⟩
  rename_i ha
  apply pair_system (coupled_valid d w h hn) b (lt_of_not_ge ha)
  rw [l₂,r₂]
  exact ⟨⟨(lt_of_not_ge ha).le,hz.1.2⟩,hz.2⟩

theorem field_density (h : S.Oriented) (hn : Nonexpanding S) (hz : z ∈ w.box) :
    0 < (field d w b i z).ρ z := by
  rw [←field_phase]
  exact ((field_system d w b z h hn hz).eqs i).density

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.row_interior
#print axioms Kasumi.Impact.Film.pair_system
#print axioms Kasumi.Impact.Film.sheet_ends
#print axioms Kasumi.Impact.Film.common_east
#print axioms Kasumi.Impact.Film.pair_phase
#print axioms Kasumi.Impact.Film.field_phase
#print axioms Kasumi.Impact.Film.field_system
#print axioms Kasumi.Impact.Film.field_density
