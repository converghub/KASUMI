import PressureExactDual

/-! Solver-independent rational check. A pointwise linear pressure equation attains the lower value. Two endpoint quadratics in one other pressure bound every real parameter. -/
namespace Kasumi.PressureExact
open PressureWork

structure Packet (V : Type*) where
  atParam : ℚ
  primal : QVec V
  dual : QVec V

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (c : Engine a)

def testQ (s z : QVec V) :=
  let r := fun e => (a.w e)⁻¹
  (squareQ r a.u-squareQ r a.f-squareQ s a.p)/2 -
    (innerQ z (netQ c a.u) - innerQ z (action c s z)/2)

def ceilingQ (z : QVec V) := max (testQ c a.s₀ z) (testQ c a.s₁ z)

def proves (order : Ordering) (q L U : ℚ) : Bool :=
  match order with
  | .lt => decide (U < q)
  | .eq => decide (L = q ∧ U ≤ q)
  | .gt => decide (q < L)

def check (q : ℚ) (order : Ordering) (m : Packet V) : Bool :=
  decide (0 ≤ m.atParam ∧ m.atParam ≤ 1 ∧
    ∀ i, action c (storage a m.atParam) m.primal i=netQ c a.u i) &&
    proves order q (workQ c m.atParam m.primal) (ceilingQ c m.dual)

theorem test_embed {g : Mesh V E} {s : QVec V} (h : Matches a s g) (z : QVec V) :
    (testQ c s z:ℝ)=error g (embed a.u) (embed a.p) (embed a.f) (embed z) := by
  have hr : R g = embed (fun e => (a.w e)⁻¹) := by
    funext i
    rw [R,h.w,embed_at,embed_at,Rat.cast_inv]
  simp only [testQ,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,inner_embed,square_embed,
    net_embed c h,action_embed c h z,error,stored,hr,h.coeff,value,energy,green]

theorem ceiling_embed (z : QVec V) : (ceilingQ c z:ℝ)=worstTrial (first a) (last a)
    (embed a.u) (embed a.p) (embed z) (embed a.f) := by
  rw [ceilingQ,worstTrial,←test_embed c (left_data a),←test_embed c (right_data a)]
  push_cast
  rfl

omit [Fintype V] in
theorem primal_iff (m : Packet V) (ht : (m.atParam:ℝ) ∈ Domain) :
    (∀ i, action c (storage a m.atParam) m.primal i=netQ c a.u i) ↔
      Solves (interpolate (first a) (last a) ht) (embed a.u) (embed m.primal) := by
  have hm := path_data a m.atParam ht
  rw [Solves,←action_embed c hm _,←net_embed c hm]
  exact ⟨fun he => congrArg embed (funext he),
    fun he i => Rat.cast_injective (α:=ℝ) (congrFun he i)⟩

theorem packet_upper (z : QVec V) {b : ℝ} (hb : b ∈ Domain) :
    objective a b ≤ ceilingQ c z := by
  rw [ceiling_embed]
  exact whole_cap _ _ (layouts a) (weights a) _ _ _ _ hb

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.test_embed
#print axioms Kasumi.PressureExact.ceiling_embed
#print axioms Kasumi.PressureExact.primal_iff
#print axioms Kasumi.PressureExact.packet_upper
