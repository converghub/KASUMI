import ImpactEchoBlind
import ImpactEchoTransfer

/-! A pressure-only experiment can be designed without knowing the gas
exponent. Two mismatched loads separated on the release interval
also suffice, even if both are very soft. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} (ha : Fits o a) (hb : Fits o b)

theorem impedance_test (L : Load) (hz : o.Z / 2 ≤ L.Z o.d) :
    L.v (o.d/4) < o.piston := by
  have hp := o.rise
  have hr := L.pos
  have hv := L.Z_pos (show 0 ≤ o.d/4 by positivity)
  have hd := L.Z_sq hp.le
  have hq := L.Z_sq (show 0 ≤ o.d/4 by positivity)
  have hZ : L.Z o.d < 2*L.Z (o.d/4) := by
    nlinarith only [hd,hq,hr,hv,L.Z_pos hp.le]
  rw [Load.v,Shot.piston,div_lt_div_iff₀ hv o.Z_pos]
  nlinarith only [mul_lt_mul_of_pos_left (show o.Z < 4*L.Z (o.d/4) by linarith) hp]

include ha hb in
theorem decisive_pressure (L : Load) (hn : L.Z o.d ≠ o.Z)
    (hi : o.d/4 ≤ (incident o a).star L) (he : (incident o a).star L = (incident o b).star L) :
    a = b := by
  apply Classical.byContradiction
  intro h
  obtain ⟨t,ht,hq⟩ := observed ha hb h
  have hb' := ((hq L).mp he).resolve_left hn
  exact not_le.mpr ht.2 (hi.trans_eq ((transmitted L ht.1.le).mpr hb'))

include ha in
theorem avoids_blind (L : Load) (hz : o.Z / 2 ≤ L.Z o.d) :
    o.d/4 < (incident o a).star L := by
  have ht : 0 < o.d/4 := by have := o.rise; positivity
  have hf := (impedance_test L hz).trans_le (reduces ha ht.le (by linarith [o.rise]))
  let i := incident o a
  refine lt_of_not_ge (fun h => ?_)
  have he := (i.compare_high L ht.le).mp h
  unfold Incident.residual at he
  change L.v (o.d/4) < i.v - i.post.curve (o.d/4-i.d) at hf
  linarith only [he,hf]

include ha hb in
theorem one_receiver (L : Load) (hz : o.Z / 2 ≤ L.Z o.d) (hn : L.Z o.d ≠ o.Z) :
    (incident o a).star L = (incident o b).star L ↔ a = b := by
  constructor
  · exact decisive_pressure ha hb L hn (avoids_blind ha L hz).le
  rintro rfl
  rfl

include ha hb in
theorem two_receivers (L R : Load) (hl : L.Z o.d ≠ o.Z) (hr : R.Z o.d ≠ o.Z)
    (hs : ∀ x ∈ Ioo 0 (o.d/4), L.v x ≠ R.v x) :
    ((incident o a).star L = (incident o b).star L ∧
      (incident o a).star R = (incident o b).star R) ↔ a = b := by
  constructor
  · rintro ⟨e,f⟩
    apply Classical.byContradiction
    intro h
    obtain ⟨t,ht,hq⟩ := observed ha hb h
    exact hs t ht ((((hq L).mp e).resolve_left hl).trans (((hq R).mp f).resolve_left hr).symm)
  rintro rfl
  exact ⟨rfl,rfl⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.impedance_test
#print axioms Kasumi.Impact.Echo.decisive_pressure
#print axioms Kasumi.Impact.Echo.avoids_blind
#print axioms Kasumi.Impact.Echo.one_receiver
#print axioms Kasumi.Impact.Echo.two_receivers
