import PressureExactSparseRun
import PressureExactCertificate

/-! At a rational maximizer p/d the number of pressure probes is at most n+3⌊√n⌋+2 once 2^n>(p+d)². This leading constant comes without knowing the denominator. Strict inequalities retain the original per-stage test. -/
namespace Kasumi.PressureExact
open PressureWork
variable {n p d : ℕ} {x v M : ℝ} {q : ℚ}

theorem enough_rational (hd : 0<d) (hx : x=(p:ℝ)/d) (hn : (p+d)^2<2^n) :
    Enough x v M q (visit n) :=
  Or.inr ⟨gate_visit n,p,d,hd,hx,
    hn.trans_le (Nat.pow_le_pow_right (by decide) (next_visit n))⟩

theorem enough_exists (h : Resolved x v M q n) : ∃ m, Enough x v M q m := by
  rcases h with hh|⟨p,d,hd,hx,hn⟩
  · exact ⟨n,Or.inl hh⟩
  exact ⟨_,enough_rational hd hx hn⟩

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (l : Labels a) (c : Engine a) (q : ℚ)

omit [DecidableEq V] in
theorem eventual_peak (a : Data V E) :
    ∃ x ∈ Domain, PeakAt (objective a) x ∧ ∃ n, Enough x (objective a x) (scale a) q n := by
  obtain ⟨x,hx,hp⟩ := has_peak a
  by_cases he : objective a x=q
  · obtain ⟨t,ht,hm⟩ := has_rational_peak a hx hp he
    exact ⟨t,ht,hm,enough_exists
      (rational_resolved ht.1 (Nat.lt_two_pow_self (n:=(t.num.toNat+t.den)^2)))⟩
  obtain ⟨_,hn⟩ := strict_resolved (M:=scale a) (x:=x) he
  exact ⟨x,hx,hp,enough_exists hn⟩

theorem schedule_stops : WillStop (quick l c) q initial := by
  obtain ⟨x,hx,hp,n,hn⟩ := eventual_peak q a
  exact ⟨n,_,_,_,fast_calibrated l c,hx,hp,start_window hx,Nat.zero_le _,hn⟩

def scheduled : Measured := marchQueries (quick l c) q initial 0 (schedule_stops l c q)

theorem schedule_bound (hx : x ∈ Domain) (hp : PeakAt (objective a) x)
    (hn : Enough x (objective a x) (scale a) q n) :
    let r := scheduled l c q
    Certificate (objective a) q r.report ∧ Located (quick l c) x r.report ∧
    r.report.window.depth ≤ n ∧ r.calls ≤ budget n.succ := by
  have h₀ : Enough x (objective a x) (scale a) q (initial.depth+n) := by
    simpa only [initial,Nat.zero_add] using hn
  obtain ⟨hr,hs,hd,hb⟩ := measured_valid (fast_calibrated l c) hx hp
    (start_window hx) n 0 h₀ (schedule_stops l c q)
  rw [show initial.depth=0 from rfl,Nat.zero_add] at hd
  rw [show budget initial.depth=0 from rfl,Nat.add_zero,Nat.zero_add] at hb
  exact ⟨hr,hs,hd,hb.trans (increasing (Nat.succ_le_succ hd))⟩

theorem schedule_decides :
    ExactOrder (objective a) q (sign q (scheduled l c q).report) := by
  obtain ⟨x,hx,hp,_,hn⟩ := eventual_peak q a
  exact exact_sign (schedule_bound l c q hx hp hn).1 hx hp

theorem schedule_strict (hx : x ∈ Domain) (hp : PeakAt (objective a) x)
    (hn : scale a/(2:ℝ)^(n+1) < |objective a x-q|) :
    (scheduled l c q).calls ≤ n+1+(n+1).sqrt :=
  (schedule_bound l c q hx hp (Or.inl hn)).2.2.2

theorem schedule_contact (hd : 0<d) (hx : (p:ℝ)/d ∈ Domain)
    (hp : PeakAt (objective a) ((p:ℝ)/d)) (hn : (p+d)^2<2^n) :
    (scheduled l c q).calls ≤ n+3*n.sqrt+2 :=
  (schedule_bound l c q hx hp (enough_rational hd rfl hn)).2.2.2.trans (bill_contact n)

theorem schedule_packet :
    let r := (scheduled l c q).report
    check c q (sign q r) (makePacket l c r)=true := by
  obtain ⟨x,hx,hp,_,hn⟩ := eventual_peak q a
  obtain ⟨hv,hr,_⟩ := schedule_bound l c q hx hp hn
  exact located_passes l c hx hp hv hr

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.enough_rational
#print axioms Kasumi.PressureExact.enough_exists
#print axioms Kasumi.PressureExact.eventual_peak
#print axioms Kasumi.PressureExact.schedule_stops
#print axioms Kasumi.PressureExact.schedule_bound
#print axioms Kasumi.PressureExact.schedule_decides
#print axioms Kasumi.PressureExact.schedule_strict
#print axioms Kasumi.PressureExact.schedule_contact
#print axioms Kasumi.PressureExact.schedule_packet
