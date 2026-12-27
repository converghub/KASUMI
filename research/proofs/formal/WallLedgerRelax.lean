import WallLedgerEllipse

/-! The relaxation remembers a weighted inner product and a common
orthogonal projector. It deliberately forgets the incidence matrix. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork

variable {E : Type*} [Fintype E] (w : Vec E)

structure Split (w : Vec E) where
  L : Vec E →ₗ[ℝ] Vec E
  twice : ∀ f, L (L f) = L f
  swap : ∀ f k, bil w (L f) k = bil w f (L k)

def ray (r : Vec E) : Vec E →ₗ[ℝ] Vec E where
  toFun f := ((bil w r f) / sqN w r) • r
  map_add' f k := by rw [map_add,add_div,add_smul]
  map_smul' c f := by
    rw [map_smul,smul_eq_mul,mul_div_assoc,←smul_smul]
    rfl

theorem ray_apply (r f : Vec E) :
    ray w r f = (bil w r f / sqN w r) • r := rfl

theorem ray_twice (r f : Vec E) (hw : ∀ i, 0 < w i) :
    ray w r (ray w r f) = ray w r f := by
  by_cases hr : r=0
  · subst r
    simp [ray_apply]
  have hn := (sq_pos _ _ hw hr).ne'
  rw [ray_apply,ray_apply,map_smul,smul_eq_mul]
  change ((bil w r f / sqN w r) * sqN w r / sqN w r) • r = _
  rw [div_mul_cancel₀ _ hn]

theorem ray_swap (r f k : Vec E) :
    bil w (ray w r f) k = bil w f (ray w r k) := by
  rw [ray_apply,ray_apply,map_smul,LinearMap.smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,commute w f r]
  ring

def beam (r : Vec E) (hw : ∀ i, 0 < w i) : Split w :=
  ⟨ray w r,fun f => ray_twice w r f hw,ray_swap w r⟩

theorem realizes (h r : Vec E) (hw : ∀ i, 0 < w i) (hr : sqN w r = bil w r h) :
    (beam w r hw).L h = r := by
  change ray w r h = _
  rw [ray_apply,←hr]
  by_cases h₀ : r=0
  · rw [h₀,smul_zero]
  rw [div_self (sq_pos _ _ hw h₀).ne',one_smul]

def disk (a b c x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ a ∧ (2*y-c)^2 ≤ a*b ∧ (a*y-c*x)^2 ≤ x*(a-x)*(a*b-c^2)

def reaches (h k : Vec E) (x y : ℝ) : Prop :=
  ∃ Z : Split w, bil w (Z.L h) h = x ∧ bil w (Z.L h) k = y

theorem hits (h k : Vec E) (hw : ∀ i, 0 < w i) {x y : ℝ}
    (hz : reaches w h k x y) :
    disk (sqN w h) (sqN w k) (bil w h k) x y := by
  rcases hz with ⟨Z,rfl,rfl⟩
  have hr : sqN w (Z.L h)=bil w (Z.L h) h := by
    rw [sqN,←Z.swap,Z.twice]
  have hn : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hq : sqN w ((2:ℝ) • Z.L h-h) = sqN w h := by
    rw [sq_sub,sq_scale,map_smul,LinearMap.smul_apply,smul_eq_mul,hr];ring
  refine ⟨hr ▸ sq_nonnegative (Z.L h) hn,?_,?_,ellipse_general h k w (Z.L h) hw hr⟩
  · have he := sq_nonnegative (Z.L h - h) hn
    rw [sq_sub,hr] at he
    linarith
  · have ht := cs w ((2:ℝ) • Z.L h-h) k hn
    rwa [hq,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at ht

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.ray_apply
#print axioms Kasumi.WallLedger.ray_twice
#print axioms Kasumi.WallLedger.ray_swap
#print axioms Kasumi.WallLedger.realizes
#print axioms Kasumi.WallLedger.hits
