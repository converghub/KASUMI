import ImpactSecondGas

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! The gas pattern admits a returning compression, exact match or a
sheared fan. Continuity of the mass flux treats the head of the fan.
The isentropic fan has no interior or edge production. -/

variable {S : Stack} (w : Window S) (b : Bool) (a e : ℝ)

def reflected : Tile :=
  let l := still w.left
  let r := path 0 0 S.water.v
  let m := path 0 0 (S.gas.rear S.liquid.load)
  let n := path 0 0 (S.gas.tip S.liquid.load)
  let B := S.gas.middle S.liquid.load S.gasSignal 0 0
  let s := S.gas.post.entropy
  if S.gas.delta S.liquid.load = 0 then gas a e l r b S.gas.a.g S.incident s else
    beside n (beside m (gas a e l m b S.gas.a.g S.incident s) (gas a e m n b S.gas.a.g B s))
      (gas a e n r b S.gas.a.g S.gasStar (S.gas.out S.liquid.load).entropy)

def gasShock (S : Stack) (a e : ℝ) (φ : Scalar) :=
  span a e (path 0 0 (S.gas.tip S.liquid.load)) φ * S.gas.reflectEntropy S.liquid.load

theorem reflected_law {a e : ℝ} (ha : 0 ≤ a) (he : e ≤ w.finish) (ht : a < e)
    {φ : Scalar} (hp : ContDiff ℝ 1 φ) :
    Law φ b a e (still w.left) (path 0 0 S.water.v) (reflected w b a e)
      (gasWall w a e φ) 0 (gasShock S a e φ) := by
  have hv := w.gas_valid ha he
  rw [Window.gas,Incident.track] at hv
  rw [reflected,gasShock]
  by_cases h : S.gas.delta S.liquid.load = 0
  · rw [if_pos h,Row.valid] at hv
    rw [if_pos h,(S.gas.entropy_release _ h.le).2,mul_zero]
    have p := gas_law b S.gas.a.g S.gas.post.entropy hv ht hp (fun _ => rfl)
      (fun z _ _ => S.gas.entropy_before _ _ _ z)
    have hr : Entropy.edge a e φ (path 0 0 S.water.v) S.incident S.gas.post.entropy = 0 := by
      apply Entropy.impermeable
      intro z
      rw [Stack.incident,←S.gas.after_match _ _ _ _ h]
      exact (S.gas.transmit_v S.liquid).symm
    unfold Stack.incident at hr
    rw [hr] at p
    exact p
  simp only [if_neg h,Incident.packet,Row.valid,Row.east,Row.west,Row.first,Row.last] at hv
  obtain ⟨⟨p,q,_,c⟩,k,_,_⟩ := hv
  have hy (z : X) : (S.gas.middle S.liquid.load S.gasSignal 0 0).v z 1 = 0 := by
    unfold Incident.middle
    split <;> rfl
  have u := gas_law b S.gas.a.g S.gas.post.entropy p ht hp (fun _ => rfl)
    (fun z _ _ => S.gas.entropy_before _ _ _ z)
  have v := gas_law b S.gas.a.g S.gas.post.entropy q ht hp hy
    (fun _ hz hy => S.gas.entropy_middle _ _ _ _ (ha.trans_lt hy) hz.2.1.2)
  have t := gas_law b S.gas.a.g (S.gas.out S.liquid.load).entropy k ht hp (fun _ => rfl)
    (fun z _ _ => S.gas.entropy_after _ _ _ _ z)
  have j := spatial u v (Entropy.continuity p q c hp S.gas.post.entropy)
  have f := S.gas.tip_source S.liquid.load S.gasSignal 0 0 (path 0 0 S.water.v) id ha hp q k
  rw [Incident.identity_reflected,id_eq,id_eq] at f
  have hr : Entropy.edge a e φ (path 0 0 S.water.v) S.gasStar (S.gas.out S.liquid.load).entropy = 0 :=
    Entropy.impermeable (fun _ => (S.gas.transmit_v S.liquid).symm) _ _ _ _
  unfold Stack.gasStar at hr
  rw [hr] at t
  rw [if_neg h]
  simpa only [zero_add] using spatial j t f

theorem reflected_first (φ : Scalar) :
    (reflected w b a e).first φ = Entropy.gasCut w id φ a := by
  unfold reflected Entropy.gasCut Incident.trackCut
  split <;> rfl

theorem reflected_last (φ : Scalar) :
    (reflected w b a e).last φ = Entropy.gasCut w id φ e := by
  unfold reflected Entropy.gasCut Incident.trackCut
  split <;> rfl

theorem gas_collision (φ : Scalar) :
    (incoming w b).last φ = (reflected w b 0 S.arrive).first φ := by
  rw [reflected_first,Entropy.gasCut,Incident.trackCut_start _ _ _ _ _ _ _ _ _ (path_start _ _ _)]
  simp only [incoming,beside,Pi.add_apply,gas,Entropy.cut,still_pos,path_start,slice_zero,
    mul_zero,add_zero,id_eq]
  rfl

theorem gas_reflection_join (φ : Scalar) :
    (reflected w b 0 S.arrive).last φ = (reflected w b S.arrive w.finish).first φ := by
  rw [reflected_first,reflected_last]

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.reflected_law
#print axioms Kasumi.Impact.Film.Second.reflected_first
#print axioms Kasumi.Impact.Film.Second.reflected_last
#print axioms Kasumi.Impact.Film.Second.gas_collision
#print axioms Kasumi.Impact.Film.Second.gas_reflection_join
