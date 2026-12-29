import ImpactAtlasFrame

/-! Displacement compatibility and material boundary sources for all nine
components. The co-normal need not have a nonzero spatial part. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable (g : Graph) (x : X) (l r : Body)

def carrier (b : Body) := through g x (mass b)
def charge (b : Body) (k : Axis) := through g x (row b (.column k))

def transported (k : Axis) :=
  if carrier g x l = 0 then charge g x r k - charge g x l k else 0

def swept (j k : Axis) :=
  if carrier g x l = 0 then charge g x l k * l.v x j - charge g x r k * r.v x j else 0

def SameMaterial :=
  carrier g x l ≠ 0 → l.solid = r.solid

def Compatible :=
  carrier g x l ≠ 0 → l.solid = true →
    ∀ k, Piola.RankOne l r (space g x) (speed g x) x k

def KineticJump :=
  ∀ k, transfer g x l r (.column k) = transported g x l r k ∧
    ∀ j, transfer g x l r (.strain j k) = swept g x l r j k

theorem piola_normal (C : Current) :
    through g x C = Piola.normalFlux C (space g x) (speed g x) x :=
  vector_normal _ _ _

theorem material_charge (b : Body) (j k : Axis) (hm : carrier g x b = 0) :
    through g x (row b (.strain j k)) = -(charge g x b k * b.v x j) := by
  have hz : through g x 0 = 0 := by simp [through,Wedge.work]
  cases h : b.solid with
  | false => simp [row,charge,solidOnly,h,hz]
  | true =>
    rw [carrier,piola_normal] at hm
    simp only [row,charge,solidOnly,h,if_true,piola_normal,Piola.evolution_normal,hm,
      zero_mul,zero_sub]

variable {g x l r}

theorem material_kinematics (hl : carrier g x l = 0) (hr : carrier g x r = 0) :
    KineticJump g x l r := by
  intro k
  constructor
  · rw [transported,if_pos hl]; rfl
  intro j
  rw [swept,if_pos hl,transfer,material_charge _ _ _ _ _ hr,material_charge _ _ _ _ _ hl]
  ring

theorem crossing_kinematics (hm : carrier g x r = carrier g x l)
    (ht : SameMaterial g x l r) :
    KineticJump g x l r ↔ Compatible g x l r := by
  by_cases h : carrier g x l = 0
  · exact iff_of_true (material_kinematics h (hm.trans h))
      (fun hn => (hn h).elim)
  have ht' := ht h
  cases hl : l.solid with
  | false =>
    have hr := ht'.symm.trans hl
    have hz : through g x 0 = 0 := by simp [through,Wedge.work]
    simp [KineticJump,Compatible,transported,swept,transfer,row,solidOnly,h,hl,hr,hz]
  | true =>
    have hr := ht'.symm.trans hl
    have e : ∀ k, Piola.Jump l r (space g x) (speed g x) x k ↔
        Piola.RankOne l r (space g x) (speed g x) x k := by
      rw [carrier,carrier,piola_normal,piola_normal] at hm
      have h' : Piola.normalFlux (mass l) (space g x) (speed g x) x ≠ 0 := by
        rw [←piola_normal]
        exact h
      exact fun _ => Piola.crossing_iff hm.symm h'
    simp only [KineticJump,Compatible,transported,swept,h,if_false,hl,hr,forall_const,
      transfer,row,solidOnly,if_true,piola_normal,sub_eq_zero]
    simp only [←e,Piola.Jump,eq_comm]
    exact ⟨fun k _ => k,fun k => k h⟩

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.piola_normal
#print axioms Kasumi.Impact.Atlas.Flow.material_charge
#print axioms Kasumi.Impact.Atlas.Flow.material_kinematics
#print axioms Kasumi.Impact.Atlas.Flow.crossing_kinematics
