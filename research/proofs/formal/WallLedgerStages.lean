import WallLedgerClip

/-! Keep exact projection loss, pressure error, rounding the pressure
difference, rounding the addition and storing the face separate. Only the
first two involve the hidden solution; their *sum* is known exactly.
The intermediate vectors may be supplied by any verified arithmetic model. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)


def work (a b : Vec E) := (sqN (R g) b - sqN (R g) a)/2

def FiveTerms (u : Vec E) (a : Vec V) (c₁ c₂ v : Vec E) : Prop :=
  let c₀ := corrected g u a
  let loss := sqN (R g) (Q g u)/2
  let pressure := pressureSq g u a/2
  let diff := work g c₀ c₁
  let plus := work g c₁ c₂
  let save := work g c₂ v
  work g u c₀ = -loss + pressure ∧
  work g u v = -loss + pressure + diff + plus + save ∧
  kinetic g u v / 2 = pressure + diff + plus + save ∧
  drift g u v a / 2 = diff + plus + save

theorem budget (u : Vec E) (a : Vec V) (c₁ c₂ v : Vec E) : FiveTerms g u a c₁ c₂ v := by
  have h := split_storage g u v a
  rw [kinetic,drift] at h
  have ho := orthogonal g u
  dsimp only [FiveTerms,work,drift,kinetic]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h,ho]

theorem change_of_sign (u v : Vec E) (a : Vec V) :
    kinetic g u v < 0 ↔ drift g u v a < -pressureSq g u a := by
  rw [split_storage g u v a]
  constructor <;> intro h <;> linarith only [h]

theorem reversal {u h : Vec E} {p : Vec V} (hu : Cert g u p h) (c v : Vec E)
    (before : retainedHi (sqN (R g) (corrected g u p)) (sqN (R g) u) < sqN (R g) c/2)
    (after : sqN (R g) v/2 < retainedLo (sqN (R g) (corrected g u p)) (sqN (R g) h)) :
    0 < kinetic g u c ∧ kinetic g u v < 0 ∧ work g c v < -kinetic g u c/2 := by
  obtain ⟨lo,hi⟩ := kept g hu
  rw [kinetic,kinetic,work]
  refine ⟨?_,?_,?_⟩ <;> linarith only [lo,hi,before,after]

theorem rounded_data {u h : Vec E} {p : Vec V} (hu : Cert g u p h)
    (a : Vec V) (c₁ c₂ v : Vec E) :
    let n := sqN (R g) (corrected g u p)
    let lo := retainedLo n (sqN (R g) h)
    let hi := retainedHi n (sqN (R g) u)
    FiveTerms g u a c₁ c₂ v ∧ linked g u c₁ a lo hi ∧
    linked g u c₂ a lo hi ∧ linked g u v a lo hi :=
  ⟨budget g u a c₁ c₂ v,clipped g hu c₁ a,clipped g hu c₂ a,clipped g hu v a⟩

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.budget
#print axioms Kasumi.WallLedger.change_of_sign
#print axioms Kasumi.WallLedger.reversal
#print axioms Kasumi.WallLedger.rounded_data
