import ConditionLock

/-! Compare transformed algebraic endpoints with all three outcomes. Strict inequalities need only interval separation. Equality additionally uses a common-root certificate. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}
variable {t a b : ℚ} {J : Box ℚ} {C : ℕ → Box ℚ}
variable {d : Ordering}

def Says (x y : ℝ) : Ordering → Prop
  | .lt => x<y
  | .eq => x=y
  | .gt => y<x

def quick (t : ℚ) (I J : Box ℚ) : Option Ordering :=
  if bend t J.2<I.1 then some .lt else
  if I.2<bend t J.1 then some .gt else none

def probe (t : ℚ) (ps qs : List Pol) (I J : Box ℚ) : Option Ordering :=
  match quick t I J with
  | some c => some c
  | none => if contact t ps qs I J then some .eq else none

theorem quick_sound (ht : 0≤t) (h₀ : 0≤J.1) (hl : l∈interval I) (hu : u∈interval J)
    (h : quick t I J=some d) : Says (bend (t:ℝ) u) l d := by
  have hh : (0:ℝ)≤J.1 := by exact_mod_cast h₀
  rw [quick] at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    have hx : bend (t:ℝ) (J.2:ℝ)<I.1 := by rw [←bend_cast]; exact_mod_cast hc
    exact (bend_mono ht (hh.trans hu.1) hu.2).trans_lt (hx.trans_le hl.1)
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    have hx : (I.2:ℝ)<bend (t:ℝ) (J.1:ℝ) := by rw [←bend_cast]; exact_mod_cast hc
    exact hl.2.trans_lt (hx.trans_le (bend_mono ht hh hu.1))
  contradiction

theorem probe_sound (ht : 0≤t) (h₀ : 0≤J.1) (hl : l∈interval I) (hu : u∈interval J)
    (hp : Hit ps l) (hq : Hit qs u) (h : probe t ps qs I J=some d) :
    Says (bend (t:ℝ) u) l d := by
  rw [probe] at h
  cases he : quick t I J with
  | some c =>
    rw [he] at h
    obtain rfl := Option.some.inj h
    exact quick_sound ht h₀ hl hu he
  | none =>
    simp only [he] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact (contact_sound ht h₀ hl hu hp hq ‹_›).symm
    contradiction

theorem compare_tendsto {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (h : x<y) : ∀ᶠ i in atTop, f i<g i := by
  filter_upwards [(hf.sub hg).eventually_lt_const (sub_neg.mpr h)] with i hi
  exact sub_neg.mp hi

theorem probe_stable (ht : 0≤t) (hu : 0≤u) (hp : Clean ps) (hq : Clean qs)
    (hB : Focus B l) (hC : Focus C u) :
    ∀ᶠ k in atTop, (probe t ps qs (B k) (C k)).isSome=true := by
  rcases lt_trichotomy (bend (t:ℝ) u) l with h|h|h
  · filter_upwards [compare_tendsto (bend_tends ht hu hC.to_right)
      hB.to_left h] with k hk
    change bend (t:ℝ) ((C k).2:ℝ)<(B k).1 at hk
    rw [←bend_cast,Rat.cast_lt] at hk
    simp [probe,quick,hk]
  · subst l
    filter_upwards [contact_stable ht hu hp hq hB hC] with k hk
    rw [probe]
    cases quick t (B k) (C k) <;> simp [hk]
  filter_upwards [compare_tendsto hB.to_right
    (bend_tends ht hu hC.to_left) h] with k hk
  change ((B k).2:ℝ)<bend (t:ℝ) ((C k).1:ℝ) at hk
  rw [←bend_cast,Rat.cast_lt] at hk
  by_cases hh : bend t (C k).2<(B k).1 <;> simp [probe,quick,hk,hh]

end Kasumi.Condition
#print axioms Kasumi.Condition.quick_sound
#print axioms Kasumi.Condition.probe_sound
#print axioms Kasumi.Condition.compare_tendsto
#print axioms Kasumi.Condition.probe_stable
