import ImpactTwinCurve

/-! Exact support of the measured distinction. In the larger fan
pressure and axial velocity cannot both agree. At its tail and up
to the gas side of the contact, density alone separates the records. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film Set

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T} {z : X}

def materialRead (C : Capture) (j i : Bool) (z : X) :=
  let B := sample C j i z
  (B.p z,B.v z 0,B.ρ z)

def changed (S T : Stack) (z : X) :=
  0 < z 0 ∧ T.gas.rear T.liquid.load * z 0 < z 1 ∧ z 1 ≤ S.water.v * z 0

theorem plateau_closed (d : Setup) (u : Window S) (j i : Bool)
    (hn : S.gas.delta S.liquid.load < 0) (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hl : S.gas.tip S.liquid.load * z 0 ≤ z 1) (hx : z 1 ≤ S.water.v * z 0) :
    (sample (record d u) j i z).ρ z = (S.gas.out S.liquid.load).ρ := by
  rcases hl.eq_or_lt with e|h
  · have hr := mul_lt_mul_of_pos_right (fan_wide _ _ hn) ht
    rw [gas_sample d u j i hn ht he hx,if_pos e.ge,if_neg (not_le.mpr (hr.trans_eq e)),
      Incident.out,dif_pos hn]
    change Fan.rho S.gas.post S.gas.v (Fan.xi 0 0 z) = _
    have hy : Fan.xi 0 0 z = S.gas.tip S.liquid.load := by
      rw [Fan.xi,sub_zero,sub_zero,←e,mul_div_cancel_right₀ _ ht.ne']
    rw [hy,Incident.tip,if_pos hn]
    exact (Fan.tail_values _ _ (S.gas.range _)).2.1
  exact plateau d u j i hn ht he h hx

namespace Twin

variable (p : Twin o a b S T)
include p

theorem response_ne {x : ℝ} (h : x ∈ Ioo S.water.d o.d) :
    response o a x ≠ response o b x := by
  obtain ⟨t,_,ht⟩ := blind_ordered p.first p.second p.order
  have hs := (star_equal S.liquid.load).mp p.crossing
  have hx : (incident o a).star S.liquid.load = S.water.d := by rw [←p.gas]; rfl
  rw [hx] at hs
  have hd := ((ht _ S.water.strong.le).mp hs).resolve_left (h.1.trans h.2).ne
  intro e
  exact h.1.ne (hd.trans (((ht x (S.water.strong.trans h.1).le).mp e).resolve_left h.2.ne).symm)

theorem fan_distinction (w : Shared u v) (d : Setup) (j i : Bool)
    (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hl : T.gas.rear T.liquid.load * z 0 < z 1) (hr : z 1 < T.gas.tip T.liquid.load * z 0) :
    let B := sample (record d u) j i z
    let C := sample (record d v) j i z
    B.p z ≠ C.p z ∨ B.v z 0 ≠ C.v z 0 := by
  have hx := (hr.trans (mul_lt_mul_of_pos_right p.nested.2.2.2 ht)).le
  obtain ⟨x,_,x₁,x₂,_⟩ := release_curve d u j i p.released.1 ht he hx
  obtain ⟨y,_,y₁,y₂,hy⟩ := release_curve d v j i p.released.2 ht
    (he.trans_eq w.finish) (by rw [←p.common.water]; exact hx)
  have hu := hy hl hr
  rw [←p.common.water,p.other] at hu
  dsimp only
  rw [x₁,x₂,y₁,y₂,p.gas,p.other]
  change a.p + x ≠ b.p + y ∨ response o a x ≠ response o b y
  rw [p.first.pressure,p.second.pressure,ne_eq,add_right_inj]
  rcases eq_or_ne x y with h|h
  · rw [h]
    exact .inr (p.response_ne hu)
  exact .inl h

theorem outside (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish)
    (h : ¬ changed S T z) : sample (record d u) j i z = sample (record d v) j i z := by
  apply p.unobserved w d j i he
  by_contra! hn
  exact h hn

theorem distinguishes (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish) :
    materialRead (record d u) j i z ≠ materialRead (record d v) j i z ↔ changed S T z := by
  constructor
  · intro hn
    by_contra hc
    exact hn (by rw [materialRead,materialRead,p.outside w d j i he hc])
  rintro ⟨ht,hl,hx⟩ h
  simp only [materialRead,Prod.mk.injEq] at h
  rcases lt_or_ge (z 1) (T.gas.tip T.liquid.load * z 0) with hr|hr
  · exact (p.fan_distinction w d j i ht he hl hr).elim (fun e => e h.1) (fun e => e h.2.1)
  have hρ := h.2.2
  rw [plateau d u j i p.released.1 ht he
      ((mul_lt_mul_of_pos_right p.tips ht).trans_le hr) hx,
    plateau_closed d v j i p.released.2 ht (he.trans_eq w.finish) hr
      (by rw [←p.common.water]; exact hx)] at hρ
  exact p.density.ne' hρ

theorem exact_support (w : Shared u v) (d : Setup) (j i : Bool) (he : z 0 ≤ u.finish) :
    sample (record d u) j i z ≠ sample (record d v) j i z ↔ changed S T z := by
  constructor
  · exact fun h => by_contra fun hn => h (p.outside w d j i he hn)
  intro h e
  exact (p.distinguishes w d j i he).mpr h (by rw [materialRead,materialRead,e])

end Twin

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.plateau_closed
#print axioms Kasumi.Impact.Echo.Twin.response_ne
#print axioms Kasumi.Impact.Echo.Twin.fan_distinction
#print axioms Kasumi.Impact.Echo.Twin.outside
#print axioms Kasumi.Impact.Echo.Twin.distinguishes
#print axioms Kasumi.Impact.Echo.Twin.exact_support
