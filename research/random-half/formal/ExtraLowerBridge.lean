import ExtraLowerRimStep
import ExtraLowerCurl

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Bridge
open Large.Window
variable {R T M P Q : ℝ} {u : ℕ → ℝ}


def blend (u : ℕ → ℝ) (w x : ℕ) := start u w (x/w) (x%w)
def diff (u : ℕ → ℝ) (w x : ℕ) := u (x/w)-u (x/w+1)

omit [NeZero h] in
theorem blend_pos (hu : ∀ k, 0 ≤ u k) (x : ℕ) : 0 ≤ blend u w x :=
  start_nonneg hu (Nat.mod_lt _ (NeZero.pos _)).le

theorem next (u : ℕ → ℝ) (w x : ℕ) [NeZero w] :
    blend u w (x+1) = Window.point u w x := by
  have he (k : ℕ) : start u w k w = start u w (k+1) 0 := by simp [start]
  exact cycle w _ he x

theorem point_eq (u : ℕ → ℝ) (w x : ℕ) :
    Window.point u w x = blend u w x - diff u w x := by
  unfold Window.point blend diff start
  push_cast
  ring

omit [NeZero h] in
theorem formula (u : ℕ → ℝ) (f : Fin w → ℝ) (x : ℕ) :
    Window.lift u f x = blend u w x*f x + diff u w x*prior f (x%w) := by
  have hx : ((x%w:ℕ) : Fin w) = x := by ext; simp
  unfold Window.lift flow blend diff
  rw [hx]

variable {X Y : Label 128 w → ℝ} (J : Adjust X Y R T (2*M))
def swirl (u : ℕ → ℝ) (y x : ℕ) :=
  blend u w x * Rim.raise (fun i => J.ψ (i,x)) y

theorem edge (p : Label 128 w) : |J.ψ p| ≤ M := by simpa using J.cap p

theorem along (hu : ∀ k, 0 ≤ u k) (y x : ℕ)
    (hp : |prior (fun i => X (y,i)) (x%w)| ≤ P) :
    |Window.point Rim.Y 128 y * Window.lift u (fun i => X (y,i)) x +
        (swirl J u (y+1) x - swirl J u y x)| ≤
      Window.point Rim.Y 128 y * (blend u w x*R + |diff u w x| * P) +
        Rim.slope y*(blend u w x*M) := by
  let b := Window.point Rim.Y 128 y
  let v := blend u w x
  let f := fun i : Fin 128 => J.ψ (i,x)
  let r := prior (fun i => X (y,i)) (x%w)
  have hb : 0 ≤ b := by unfold b; rw [← next]; exact blend_pos Rim.pos _
  have hv : 0 ≤ v := blend_pos hu x
  have hf : ∀ i, |f i| ≤ M := fun i => edge J (i,x)
  have he : Window.point Rim.Y 128 y * Window.lift u (fun i => X (y,i)) x +
        (swirl J u (y+1) x - swirl J u y x) =
      b*(v*(X (y,x) + (f ((y:Fin 128)+1)-f y)) + diff u w x*r) +
        v*(Rim.raise f (y+1)-Rim.raise f y-b*(f ((y:Fin 128)+1)-f y)) := by
    rw [formula]
    unfold swirl v f b r
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hv]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hv]
    exact add_le_add (mul_le_mul_of_nonneg_left (J.hor y x) hv)
      (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left (Rim.variation hf y) hv).trans_eq (by unfold v; ring)

theorem across (hu : ∀ k, 0 ≤ u k) (y x : ℕ) (hz : ∑ i, Y (i,x) = 0) :
    |Window.point u w x * Window.lift Rim.Y (fun i => Y (i,x)) y -
        (swirl J u y (x+1) - swirl J u y x)| ≤
      Window.point u w x * T + |diff u w x| * M := by
  let f := fun i : Fin 128 => J.ψ (i,x)
  let g := fun i : Fin 128 => J.ψ (i,(x:Fin w)+1)
  let c := fun i : Fin 128 => Y (i,x)
  have ha : 0 ≤ Window.point u w x := by rw [← next]; exact blend_pos hu _
  have hf : ∀ i, |f i| ≤ M := fun i => edge J (i,x)
  have ht : ∀ i, |c i - (g i-f i)| ≤ T := fun i => J.ver i x
  have he : Window.point u w x * Window.lift Rim.Y (fun i => Y (i,x)) y -
        (swirl J u y (x+1) - swirl J u y x) =
      Window.point u w x * Rim.raise (fun i => c i-(g i-f i)) y + diff u w x*Rim.raise f y := by
    change Window.point u w x * Window.lift Rim.Y c y - _ = _
    rw [Rim.sub,Rim.sub,Rim.basic (f:=c) hz]
    unfold swirl f g c
    rw [next,point_eq,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha]
  exact add_le_add (mul_le_mul_of_nonneg_left (Rim.capped ht y) ha)
    (mul_le_mul_of_nonneg_left (Rim.capped hf y) (abs_nonneg _))

end Bridge

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Bridge.along
#print axioms Kasumi.Grid.Extra.Bridge.across
