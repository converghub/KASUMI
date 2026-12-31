import ImpactPiolaField

/-! Exact end terms. Both longitudinal boundaries move with the
adjacent solid. Relative mass flux is zero there, but the fluxes of
the material column and its evolution need not vanish. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def charge (S : Stack) (A : Axis) := S.solid.ρ * axis A

def wallTest (ψ : Scalar) :=
  span w.start S.arrive (still S.depth) ψ + span S.arrive w.finish (aligned S) ψ

def farTest (ψ : Scalar) := span w.start w.finish (still w.right) ψ

def velocityTest (v : ℝ) (j : Axis) (ψ : Scalar) : Scalar :=
  fun z => ψ z * axial v (d.rate * y b z) j

def wallMotion (j : Axis) (ψ : Scalar) :=
  span w.start S.arrive (still S.depth) (velocityTest d b 0 j ψ) +
  span S.arrive w.finish (aligned S) (velocityTest d b S.speed j ψ)

def farMotion (j : Axis) (ψ : Scalar) :=
  farTest w (velocityTest d b 0 j ψ)

def timeEnds (C E : Current) (ψ : Scalar) :=
  terminal w C E ψ - initial w C ψ

theorem charge_values : charge S 0 = S.solid.ρ ∧ charge S 1 = 0 ∧ charge S 2 = 0 := by
  simp [charge,axis]

theorem column_face (a : Solid.Material) {v : ℝ} (hv : v < a.c)
    (t e : ℝ) (l : Line) (ψ : Scalar) (A : Axis) :
    face t e l (test ψ (column (plate d a v b) A)) = span t e l ψ * (a.ρ * axis A) := by
  simp only [face,through_test,plate_normal d a b hv,span,integral_mul_const]

theorem evolution_face (a : Solid.Material) (t e : ℝ) (l : Line) (hv : l.s < a.c)
    (ψ : Scalar) (j A : Axis) :
    face t e l (test ψ (evolution (plate d a l.s b) j A)) =
      span t e l (velocityTest d b l.s j ψ) * -(a.ρ * axis A) := by
  simp only [face,through_test,plate_material d a b hv,span,velocityTest]
  rw [←integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

theorem column_time_ends (A : Axis) (ψ : Scalar) :
    timeEnds w (column (plate d S.solid 0 b) A) (column (plate d S.solid S.speed b) A) ψ = 0 := by
  simp [timeEnds,terminal,initial,slice,test,column_time]

theorem column_ends (h : S.Oriented) (A : Axis) (ψ : Scalar) :
    let C := column (plate d S.solid 0 b) A
    let E := column (plate d S.solid S.speed b) A
    rightEnd w C ψ = farTest w ψ * charge S A ∧
      leftEnd w C E ψ = wallTest w ψ * charge S A := by
  dsimp only
  unfold rightEnd leftEnd farTest wallTest charge
  rw [column_face d b S.solid S.solid.speed,column_face d b S.solid S.solid.speed,
    column_face d b S.solid h,add_mul]
  exact ⟨rfl,rfl⟩

theorem evolution_ends (h : S.Oriented) (j A : Axis) (ψ : Scalar) :
    let C := evolution (plate d S.solid 0 b) j A
    let E := evolution (plate d S.solid S.speed b) j A
    rightEnd w C ψ = farMotion d w b j ψ * -charge S A ∧
      leftEnd w C E ψ = wallMotion d w b j ψ * -charge S A := by
  dsimp only
  constructor
  · exact evolution_face d b S.solid w.start w.finish (still w.right) S.solid.speed ψ j A
  unfold wallMotion
  rw [add_mul]
  exact congrArg₂ (· + ·)
    (evolution_face d b S.solid w.start S.arrive (still S.depth) S.solid.speed ψ j A)
    (evolution_face d b S.solid S.arrive w.finish (aligned S) h ψ j A)

variable {ψ : Scalar} (h : S.Oriented) (hp : ContDiff ℝ 1 ψ)
include h hp

theorem column_balance (A : Axis) :
    let C := column (plate d S.solid 0 b) A
    let E := column (plate d S.solid S.speed b) A
    Weak w ψ (solidColumn d w b i A)
      ((farTest w ψ - wallTest w ψ) * charge S A + transverse w C E ψ) := by
  obtain ⟨hr,hl⟩ := column_ends d w b h A ψ
  have he := field_column d w b i h hp A
  have ht := column_time_ends d w b A ψ
  unfold timeEnds at ht
  rw [traces,hr,hl,ht,zero_add,←sub_mul] at he
  exact he

theorem evolution_balance (j A : Axis) :
    let C := evolution (plate d S.solid 0 b) j A
    let E := evolution (plate d S.solid S.speed b) j A
    Weak w ψ (solidEvolution d w b i j A)
      (timeEnds w C E ψ + (wallMotion d w b j ψ - farMotion d w b j ψ) * charge S A +
        transverse w C E ψ) := by
  obtain ⟨hr,hl⟩ := evolution_ends d w b h j A ψ
  have he := field_evolution d w b i h hp j A
  rw [traces,hr,hl,←sub_mul,mul_neg,←neg_mul,neg_sub] at he
  exact he

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.charge_values
#print axioms Kasumi.Impact.Piola.column_face
#print axioms Kasumi.Impact.Piola.evolution_face
#print axioms Kasumi.Impact.Piola.column_time_ends
#print axioms Kasumi.Impact.Piola.column_ends
#print axioms Kasumi.Impact.Piola.evolution_ends
#print axioms Kasumi.Impact.Piola.column_balance
#print axioms Kasumi.Impact.Piola.evolution_balance
