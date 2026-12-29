import ImpactEntropicRecovery

/-! Individual runs of the fitted model. Equality of the instrument
data forces alignment, including the spatial boundaries of the box.
Each datum has at most two realizations in the entire class. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo

structure Trial where
  o : Shot
  d : Setup
  a : Fluid
  S : Stack
  u : Window S
  fit : Fits o a
  gas : S.gas = incident o a
  oriented : S.Oriented
  thermal : d.start ≤ u.start

def observed (t : Trial) := data t.o t.d t.u

variable {m n t : Trial} {d : Setup} {o : Shot} {a b : Fluid}
  {S T : Stack} {u : Window S} {v : Window T}

theorem box_from_capture (h : record d u = record d v) : Shared u v :=
  ⟨congrArg Capture.start h,congrArg Capture.finish h,
    congrArg (fun c : Capture => (c.before false false).west.x) h,
    congrArg (fun c : Capture => (c.before false false).east.x) h⟩

theorem align_data (h : observed m = observed n) :
    Aligned m.d m.o m.a n.a m.u n.u := by
  have ho : m.o = n.o := congrArg Datum.shot h
  have hd : m.d = n.d := congrArg Datum.setup h
  have hr : record m.d m.u = record n.d n.u := congrArg Datum.capture h
  rw [←hd] at hr
  exact ⟨m.fit,ho.symm ▸ n.fit,m.gas,ho.symm ▸ n.gas,
    congrArg Datum.liquid h,congrArg Datum.solid h,congrArg Datum.depth h,
    congrArg Datum.f h,congrArg Datum.g h,box_from_capture hr,
    m.oriented,n.oriented,m.thermal⟩

theorem same_trial (h : observed m = observed n) (he : m.a = n.a) : m = n := by
  have ho : m.o = n.o := congrArg Datum.shot h
  have hd : m.d = n.d := congrArg Datum.setup h
  have hs := (align_data h).identical he
  have hw := (align_data h).shared
  cases m
  cases n
  simp only at ho hd he hs hw
  cases ho
  cases hd
  cases he
  cases hs
  cases shared_window_eq hw
  rfl

theorem observed_production (h : observed m = observed n) :
    m.a.production m.o.d = n.a.production m.o.d := by
  have hd : m.d = n.d := congrArg Datum.setup h
  have hr : m.S.arrive = n.S.arrive := congrArg (fun t : Datum => t.capture.arrival) h
  have hp : Solution.production m.d m.u = Solution.production n.d n.u :=
    congrArg Datum.production h
  rw [←hd] at hp
  exact (full_test (align_data h) hr).mp hp

theorem trial_fibre (h : observed m = observed n) (hne : m ≠ n) :
    {t | observed t = observed m} = {m,n} := by
  ext t
  simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  refine ⟨fun ht => ?_,?_⟩
  · rcases at_most_two m.fit (align_data h).second (align_data ht.symm).second
      (observed_production h) (observed_production ht.symm) with e|e|e
    · exact (hne (same_trial h e)).elim
    · exact .inl (same_trial ht e.symm)
    exact .inr (same_trial (ht.trans h) e.symm)
  rintro (rfl | rfl)
  · rfl
  exact h.symm

theorem datum_iff (q : Aligned d o a b u v) :
    data o d u = data o d v ↔ a = b ∨
      S.liquid.load.Z o.d = o.Z ∧ a.production o.d = b.production o.d := by
  constructor
  · intro h
    have hr : record d u = record d v := congrArg Datum.capture h
    have he : S.arrive = T.arrive := congrArg Capture.arrival hr
    exact (q.capture_iff.mp hr).imp_right fun hm =>
      ⟨hm,(full_test q he).mp (congrArg Datum.production h)⟩
  have eq (e : a = b) : data o d u = data o d v := by
    have hs := q.identical e
    have hw := q.shared
    subst T
    rw [shared_window_eq hw]
  rintro (h|⟨hm,hp⟩)
  · exact eq h
  have hr := q.matched_capture hm
  have he : S.arrive = T.arrive := congrArg Capture.arrival hr
  rcases lt_trichotomy a.g.γ b.g.γ with hg|hg|hg
  · exact data_equal q (hidden q he hg hp) hr
  · exact eq (q.first.unique q.second hg)
  exact (data_equal q.reverse (hidden q.reverse he.symm hg hp.symm) hr.symm).symm

theorem observed_collision (h : observed m = observed n) (hne : m ≠ n) :
    m.S.liquid.load.Z m.o.d = m.o.Z ∧ m.a.g.γ ≠ n.a.g.γ ∧
      m.a.production m.o.d = n.a.production m.o.d := by
  have q := align_data h
  have hd : m.d = n.d := congrArg Datum.setup h
  have hr : record m.d m.u = record n.d n.u := congrArg Datum.capture h
  rw [←hd] at hr
  have e : m.a ≠ n.a := hne ∘ same_trial h
  exact ⟨(q.capture_iff.mp hr).resolve_left e,e ∘ m.fit.unique q.second,observed_production h⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.box_from_capture
#print axioms Kasumi.Impact.Entropic.align_data
#print axioms Kasumi.Impact.Entropic.same_trial
#print axioms Kasumi.Impact.Entropic.observed_production
#print axioms Kasumi.Impact.Entropic.trial_fibre
#print axioms Kasumi.Impact.Entropic.datum_iff
#print axioms Kasumi.Impact.Entropic.observed_collision
