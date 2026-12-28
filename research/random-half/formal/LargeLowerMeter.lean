import LargeLowerOdds

/-! Evaluate exact hypergeometric overlap without computing binomial
coefficients. All five accumulators are carried at a common scale. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

namespace Odds
variable {p q t i : ℕ}

structure Meter where
  x : ℕ
  y : ℕ
  m : ℕ
  b : ℕ
  c : ℕ

def Meter.test (s : Meter) (L F : ℕ) := decide (s.c * L ≤ s.b * F)

def initial (α β : ℕ) : Meter := ⟨α,α,β,corner α α β,count α α β⟩

def down (u t i : ℕ) := (t+i+1)*(u-2*t+(t+i+1))
def up (v t i : ℕ) := (2*t-(t+i))*(v-(t+i))
def step (p q r t i : ℕ) (s : Meter) : Meter :=
  let x := s.x * up p t i * down p t i * down r t i
  let y := s.y * up q t i * down q t i * down r t i
  let m := s.m * up r t i * down p t i * down q t i
  let z := down p t i * down q t i * down r t i
  ⟨x,y,m,s.b*z+2*corner x y m,s.c*z+2*count x y m⟩

def run (p q r t α β : ℕ) : ℕ → Meter
  | 0 => initial α β
  | i+1 => step p q r t i (run p q r t α β i)

def verify (p q r t α β L F : ℕ) := (run p q r t α β t).test L F

theorem down_pos (v t i : ℕ) : 0 < down v t i := by
  unfold down
  exact Nat.mul_pos (by omega) (by omega)

theorem next_a (hp : 2*t ≤ p) (hq : 2*t ≤ q) (hi : i < t) :
    a p q t (i+1) * down q t i = a p q t i * up p t i := by
  simpa only [a,down,up,← Nat.add_assoc] using
    next_step hp hq (by omega : t+i < 2*t)

theorem positive (hp : 2*t ≤ p) (hq : 2*t ≤ q) : 0 < a p q t 0 :=
  mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

variable {r α β : ℕ}

def left (r t α : ℕ) := α*a r r t 0
def middle (p q t β : ℕ) := β*a p q t 0
def common (p q r t : ℕ) := a p q t 0*a r r t 0

private theorem advance {u v z w x y m d J' : ℕ} {J : Rule}
    (scale : ∀ x y m d, J (x*d) (y*d) (m*d) = J x y m*d)
    (hx : x*w = u*a p q t (i+1)*(z*d))
    (hy : y*w = u*a q p t (i+1)*(z*d))
    (hm : m*w = v*a r r t (i+1)*(z*d))
    (hj : J'*w = track J p q r t u v i*z) :
    (J'*d+2*J x y m)*w = track J p q r t u v (i+1)*(z*d) := by
  rw [add_mul,mul_right_comm,hj,mul_assoc 2,← scale,hx,hy,hm,scale]
  unfold track
  rw [sum_range_succ]
  ring

theorem run_scale (hp : 2*t ≤ p) (hq : 2*t ≤ q) (hr : 2*t ≤ r) (hi : i ≤ t)
    (α β : ℕ) :
    ∃ z : ℕ, 0 < z ∧
    let s := run p q r t α β i
    let w := common p q r t
    let u := left r t α
    let v := middle p q t β
    s.x*w = u*a p q t i*z ∧ s.y*w = u*a q p t i*z ∧ s.m*w = v*a r r t i*z ∧
    s.b*w = track corner p q r t u v i*z ∧ s.c*w = track count p q r t u v i*z := by
  induction i with
  | zero =>
    refine ⟨1,by decide,?_⟩
    simp only [run,initial,common,left,middle,track,range_zero,sum_empty,add_zero,mul_one,
      ← first hp hq]
    have h1 : α*a r r t 0*a p q t 0 = α*(a p q t 0*a r r t 0) := by ring
    rw [h1,mul_assoc β]
    exact ⟨rfl,rfl,rfl,(corner_scale ..).symm,by unfold count; ring⟩
  | succ i ih =>
    obtain ⟨z,hz,hx,hy,hm,hg,ha⟩ := ih (by omega)
    let d := down p t i * down q t i * down r t i
    let w := common p q r t
    let u := left r t α
    let v := middle p q t β
    let s := run p q r t α β i
    let x := s.x * up p t i * down p t i * down r t i
    let y := s.y * up q t i * down q t i * down r t i
    let m := s.m * up r t i * down p t i * down q t i
    have ex : x*w = u*a p q t (i+1)*(z*d) := by
      calc
        _ = (s.x*w) * up p t i * down p t i * down r t i := by unfold x; ring
        _ = u*z * (a p q t i * up p t i) * down p t i * down r t i := by
          rw [show s.x*w = u*a p q t i*z from hx]; ring
        _ = _ := by rw [← next_a hp hq hi]; unfold d; ring
    have ey : y*w = u*a q p t (i+1)*(z*d) := by
      calc
        _ = (s.y*w) * up q t i * down q t i * down r t i := by unfold y; ring
        _ = u*z * (a q p t i * up q t i) * down q t i * down r t i := by
          rw [show s.y*w = u*a q p t i*z from hy]; ring
        _ = _ := by rw [← next_a hq hp hi]; unfold d; ring
    have em : m*w = v*a r r t (i+1)*(z*d) := by
      calc
        _ = (s.m*w) * up r t i * down p t i * down q t i := by unfold m; ring
        _ = v*z * (a r r t i * up r t i) * down p t i * down q t i := by
          rw [show s.m*w = v*a r r t i*z from hm]; ring
        _ = _ := by rw [← next_a hr hr hi]; unfold d; ring
    refine ⟨z*d,mul_pos hz (mul_pos (mul_pos (down_pos ..) (down_pos ..)) (down_pos ..)),
      ex,ey,em,advance corner_scale ex ey em hg,?_⟩
    exact advance (J:=count) (by intros; unfold count; ring) ex ey em ha

theorem certified (hp : 2*t ≤ p) (hq : 2*t ≤ q) (hr : 2*t ≤ r) (hn : p+q = r+r)
    {L F : ℕ} (hα : 0 < α) (h : verify p q r t α β L F = true) :
    ∃ u v, 0 < volume (p+q) p q r u v ∧
      volume (p+q) p q r u v * L ≤ overlap (p+q) p q r (2*t) u v * F := by
  obtain ⟨z,hz,_,_,_,hg,ha⟩ := run_scale hp hq hr (Nat.le_refl t) α β
  have ht := of_decide_eq_true h
  have hx := Nat.mul_le_mul_right (common p q r t) ht
  rw [mul_right_comm,mul_right_comm _ F,ha,hg,corner_end hp hq hr hn,count_end hp hq hr hn,
    mul_right_comm,mul_right_comm _ _ F] at hx
  refine ⟨left r t α,middle p q t β,?_,Nat.le_of_mul_le_mul_right hx hz⟩
  exact Nat.lt_of_lt_of_le
    (mul_pos (mul_pos hα (positive hr hr)) (Nat.choose_pos (by omega : p ≤ p+q)))
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end Odds

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Odds.certified
