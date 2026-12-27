import WallLedgerRelax

/-! Exactness for the projector-only relaxation. An extra unit direction
orthogonal to the two prescribed witnesses suffices, including collinear
and zero inputs. This does not assert sharpness on a fixed mesh. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork

theorem coordinates {a b c x y : ℝ} (hg : c^2 ≤ a*b) (h : disk a b c x y) :
    ∃ α β : ℝ, α*a + β*c = x ∧ α*c + β*b = y ∧ α*x + β*y ≤ x := by
  rcases h with ⟨hx,hxa,hc,he⟩
  rcases (hx.trans hxa).eq_or_lt with ha|ha
  · subst a
    have hh : c=0 := by nlinarith only [hg]
    subst c
    have h₀ : x=0 := le_antisymm hxa hx
    have h₁ : y=0 := by nlinarith only [hc]
    exact ⟨0,0,by rw [h₀];ring,by rw [h₁];ring,by rw [h₀];simp⟩
  rcases hg.eq_or_lt with hd|hd
  · rw [hd,sub_self,mul_zero] at he
    have hy : a*y=c*x := by nlinarith only [he]
    refine ⟨x/a,0,by rw [div_mul_cancel₀ _ ha.ne'];ring,?_,?_⟩
    · field_simp
      linarith
    field_simp
    rw [div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hxa hx
  have hd' : 0 < a*b-c^2 := sub_pos.mpr hd
  refine ⟨(b*x-c*y)/(a*b-c^2),(a*y-c*x)/(a*b-c^2),?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring
  field_simp
  rw [div_le_iff₀ hd']
  apply (mul_le_mul_left ha).mp
  linarith only [he]

variable {E : Type*} [Fintype E] (w h k e : Vec E)

def Spare := sqN w e=1 ∧ bil w e h=0 ∧ bil w e k=0

theorem realize_pair (r : Vec E) (hw : ∀ i, 0 < w i) (he : Spare w h k e)
    (ho : bil w e r=0) (hn : sqN w r ≤ bil w r h) :
    reaches w h k (bil w r h) (bil w r k) := by
  let t := Real.sqrt (bil w r h - sqN w r)
  let z := r + t • e
  have h₁ : bil w z h = bil w r h := by
    rw [show z=r+t • e from rfl,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,he.2.1,smul_zero,add_zero]
  have h₂ : bil w z k = bil w r k := by
    rw [show z=r+t • e from rfl,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,he.2.2,smul_zero,add_zero]
  have hz : sqN w z = bil w z h := by
    rw [h₁,show z=r+t • e from rfl,bil_sq,he.1,commute _ r e,ho,
      show t^2 = bil w r h-sqN w r from Real.sq_sqrt (sub_nonneg.mpr hn)]
    ring
  refine ⟨beam w z hw,?_,?_⟩ <;> rw [realizes w h z hw hz] <;> assumption

theorem attainable (hw : ∀ i, 0 < w i) (he : Spare w h k e)
    {x y : ℝ} (hd : disk (sqN w h) (sqN w k) (bil w h k) x y) :
    reaches w h k x y := by
  obtain ⟨α,β,hx,hy,hs⟩ := coordinates (cs w h k (fun i => (hw i).le)) hd
  let r := α • h + β • k
  have h₁ : bil w r h = x := by
    simp only [r,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      commute w k h]
    exact hx
  have h₂ : bil w r k = y := by
    simp only [r,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact hy
  have ho : bil w e r=0 := by
    simp only [r,map_add,map_smul,he.2.1,he.2.2,smul_zero,add_zero]
  have hn : sqN w r ≤ bil w r h := by
    change bil w r (α • h+β • k) ≤ _
    rw [map_add,map_smul,map_smul,h₁,h₂,smul_eq_mul,smul_eq_mul]
    exact hs
  rw [←h₁,←h₂]
  exact realize_pair w h k e r hw he ho hn

theorem exact_disk (hw : ∀ i, 0 < w i) (he : Spare w h k e) (x y : ℝ) :
    reaches w h k x y ↔ disk (sqN w h) (sqN w k) (bil w h k) x y :=
  ⟨hits w h k hw,attainable w h k e hw he⟩

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.coordinates
#print axioms Kasumi.WallLedger.realize_pair
#print axioms Kasumi.WallLedger.attainable
#print axioms Kasumi.WallLedger.exact_disk
