import ImpactPiolaBox
import ImpactPiolaPlate

/-! Currents are computed from the selected physical solution and set to
zero in the two fluids. The pointwise identification includes times of
impact and the chosen value on each wave or material interface. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory
open Solution (right_solid wall plateSpeed classification kind mass_test_slot)

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def zeroExtend (P : Body → Current) : Current :=
  fun k z => if S.material z = .solid then P (Solution.field d w b i z) k z else 0

def solidColumn (A : Axis) := zeroExtend d w b i (fun B => column B A)

def solidEvolution (j A : Axis) := zeroExtend d w b i (fun B => evolution B j A)

def rest (S : Stack) (P : Body → Current) := P (plate d S.solid 0 b)
def driven (S : Stack) (P : Body → Current) := P (plate d S.solid S.speed b)

structure Weak (ψ : Scalar) (F : Current) (V : ℝ) : Prop where
  components : ∀ k, IntegrableOn (F k) w.box volume
  integrable : IntegrableOn (work ψ F) w.box volume
  identity : (∫ z in w.box, ∑ k, F k z * dx k ψ z) = V

theorem solid_values (z : X) (hs : S.material z = .solid) (j A : Axis) :
    let B := Solution.field d w b i z
    solidColumn d w b i A 0 z = 0 ∧
    solidEvolution d w b i j A 0 z = B.ρ z * B.F z j A ∧
    ∀ k : Axis, solidColumn d w b i A k.succ z = B.ρ z * B.F z k A ∧
      solidEvolution d w b i j A k.succ z =
        B.ρ z * B.v z k * B.F z j A - B.ρ z * B.F z k A * B.v z j := by
  simp only [solidColumn,solidEvolution,zeroExtend,if_pos hs,column_time,column_space,
    evolution_time,evolution_space,and_self,forall_const]

theorem non_solid (z : X) (hs : S.material z ≠ .solid) (j A : Axis) (k : Slot) :
    solidColumn d w b i A k z = 0 ∧ solidEvolution d w b i j A k z = 0 := by
  simp [solidColumn,solidEvolution,zeroExtend,hs]

theorem extension_mask (P : Body → Current) (ψ : Scalar) (z : X) (hz : z ∈ w.box) :
    work ψ (zeroExtend d w b i P) z = mask S (rest d b S P) (driven d b S P) ψ z := by
  have e : wall S (z 0) < z 1 → Solution.field d w b i z = plate d S.solid (plateSpeed S z) b := by
    intro hx
    have k := classification d w b i z hz
    rw [kind,(right_solid z S).mpr hx] at k
    exact k
  have hw : work ψ (zeroExtend d w b i P) z =
      if S.material z = .solid then work ψ (P (Solution.field d w b i z)) z else 0 := by
    by_cases hs : S.material z = .solid <;> simp [work,zeroExtend,hs]
  rw [hw]
  simp only [right_solid,mask,Entropy.across,Entropy.beside,aligned,waveLine,still_pos,path_pos]
  by_cases ht : z 0 ≤ S.arrive
  · have he : wall S (z 0) = S.depth := by
      rw [wall,max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero]
    rw [if_pos ht]
    rcases le_or_gt (z 1) S.depth with hx|hx
    · rw [he,if_neg (not_lt.mpr hx),if_pos hx]; rfl
    rw [if_pos (he.trans_lt hx),e (he.trans_lt hx),if_neg (not_le.mpr hx),plateSpeed,if_pos ht]
    rfl
  have he : wall S (z 0) = S.depth + S.speed * (z 0 - S.arrive) := by
    rw [wall,max_eq_left (sub_nonneg.mpr (not_le.mp ht).le)]
  rw [if_neg ht]
  rcases le_or_gt (z 1) (S.depth + S.speed * (z 0 - S.arrive)) with hx|hx
  · rw [he,if_neg (not_lt.mpr hx),if_pos hx]; rfl
  rw [if_pos (he.trans_lt hx),e (he.trans_lt hx),if_neg (not_le.mpr hx),plateSpeed,if_neg ht]
  split <;> rfl

variable {ψ : Scalar} (h : S.Oriented)

include h

theorem extension_integral (P : Body → Current) (hc : Transmission S (rest d b S P) (driven d b S P))
    (hp : ContDiff ℝ 1 ψ) :
    IntegrableOn (work ψ (zeroExtend d w b i P)) w.box volume ∧
    (∫ z in w.box, work ψ (zeroExtend d w b i P) z) =
      traces w (rest d b S P) (driven d b S P) ψ := by
  have k := mask_integral w h hc hp
  have he : work ψ (zeroExtend d w b i P) =ᵐ[volume.restrict w.box]
      mask S (rest d b S P) (driven d b S P) ψ := by
    filter_upwards [Second.box_ae w] with z hz
    exact extension_mask d w b i P ψ z hz
  exact ⟨Integrable.congr k.integrable he.symm,(integral_congr_ae he).trans k.integral⟩

theorem extension_balance (P : Body → Current) (hc : Transmission S (rest d b S P) (driven d b S P))
    (hp : ContDiff ℝ 1 ψ) :
    Weak w ψ (zeroExtend d w b i P) (traces w (rest d b S P) (driven d b S P) ψ) := by
  obtain ⟨hi,he⟩ := extension_integral d w b i h P hc hp
  refine ⟨fun k => ?_,hi,he⟩
  rw [←mass_test_slot (zeroExtend d w b i P) k]
  exact (extension_integral d w b i h P hc (contDiff_apply ℝ ℝ k)).1

theorem column_transmission (A : Axis) :
    Transmission S (column (plate d S.solid 0 b) A)
      (column (plate d S.solid S.speed b) A) :=
  ⟨⟨plate_column_smooth _ _ _ _ _,plate_constraint _ _ _ _ _⟩,
    ⟨plate_column_smooth _ _ _ _ _,plate_constraint _ _ _ _ _⟩,
    fun z => (plate_front_flux d S.solid b h z A).1⟩

theorem evolution_transmission (j A : Axis) :
    Transmission S (evolution (plate d S.solid 0 b) j A)
      (evolution (plate d S.solid S.speed b) j A) :=
  ⟨⟨plate_evolution_smooth _ _ _ _ _ _,plate_conservative d S.solid b S.solid.speed j A⟩,
    ⟨plate_evolution_smooth _ _ _ _ _ _,plate_conservative d S.solid b h j A⟩,
    fun z => (plate_front_flux d S.solid b h z A).2 j⟩

theorem field_column (hp : ContDiff ℝ 1 ψ) (A : Axis) :
    Weak w ψ (solidColumn d w b i A)
      (traces w (column (plate d S.solid 0 b) A)
        (column (plate d S.solid S.speed b) A) ψ) :=
  extension_balance d w b i h (fun B => column B A) (column_transmission d b h A) hp

theorem field_evolution (hp : ContDiff ℝ 1 ψ) (j A : Axis) :
    Weak w ψ (solidEvolution d w b i j A)
      (traces w (evolution (plate d S.solid 0 b) j A)
        (evolution (plate d S.solid S.speed b) j A) ψ) :=
  extension_balance d w b i h (fun B => evolution B j A) (evolution_transmission d b h j A) hp

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.solid_values
#print axioms Kasumi.Impact.Piola.non_solid
#print axioms Kasumi.Impact.Piola.extension_mask
#print axioms Kasumi.Impact.Piola.extension_integral
#print axioms Kasumi.Impact.Piola.extension_balance
#print axioms Kasumi.Impact.Piola.column_transmission
#print axioms Kasumi.Impact.Piola.evolution_transmission
#print axioms Kasumi.Impact.Piola.field_column
#print axioms Kasumi.Impact.Piola.field_evolution
