import PressureExactRun

/-! An explicit sufficient depth for either strict separation or exact contact. The stopping proof uses a rational location only on the equality branch. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork
variable {F : ℝ → ℝ} {o : Reader} {M x : ℝ} {w : Window} {q : ℚ}

def Resolved (x v M : ℝ) (q : ℚ) (n : ℕ) :=
  M/(2:ℝ)^(n+1) < |v-q| ∨
  ∃ p d : ℕ, 0<d ∧ x=(p:ℝ)/d ∧ (p+d)^2 < 2^n

theorem ratio_of_nonneg {r : ℚ} (hr : (0:ℝ) ≤ r) : (r:ℝ)=(r.num.toNat:ℝ)/r.den := by
  have hn := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hr)
  rw [Rat.cast_def,←Int.cast_natCast r.num.toNat,Int.toNat_of_nonneg hn]

theorem rational_resolved {r : ℚ} (hr : (0:ℝ) ≤ r) {v M : ℝ} {n : ℕ}
    (hn : (r.num.toNat+r.den)^2 < 2^n) :
    Resolved r v M q n :=
  Or.inr ⟨r.num.toNat,r.den,r.den_pos,ratio_of_nonneg hr,hn⟩

theorem strict_resolved {v M : ℝ} (he : v ≠ q) : ∃ n, Resolved x v M q n := by
  have hδ : 0 < |v-q| := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M/|v-q|) (show (1:ℝ)<2 by norm_num)
  refine ⟨n,Or.inl ((div_lt_iff₀ (by positivity)).mpr ?_)⟩
  apply (div_lt_iff₀ hδ).mp at hn
  rw [mul_comm,pow_succ]
  linarith only [hn,mul_pos (show (0:ℝ)<2^n by positivity) hδ]

variable (hc : Calibrated F o M) (hx : x ∈ Domain) (hp : PeakAt F x)

include hc hx hp

theorem within_bound (hw : Contains x w) (n : ℕ)
    (hn : Resolved x (F x) M q (w.depth+n)) : Within o q w n := by
  induction n generalizing w with
  | zero =>
    rw [Within]
    intro z he
    rcases hn with hδ|⟨p,d,hd,hr,hh⟩
    · exact (not_lt.mpr (pending_accuracy hc hx hp hw he)) hδ
    exact (not_lt.mpr (pending_height hc hx hp hw he hd hr)) hh
  | succ n ih =>
    rw [Within]
    intro z he
    obtain ⟨hz,hd⟩ := keep_peak hc hx hp hw he
    apply ih hz
    rw [hd,show w.depth+1+n=w.depth+(n+1) by omega]
    exact hn

theorem initial_bound {n : ℕ} (hn : Resolved x (F x) M q n) : Within o q initial n :=
  within_bound hc hx hp (start_window hx) n (by simpa only [initial,Nat.zero_add] using hn)

theorem initial_complete (ha : F x=q → ∃ t : ℚ, (t:ℝ) ∈ Domain ∧ PeakAt F t) :
    Eventual o q initial := by
  by_cases he : F x=q
  · obtain ⟨t,ht,hm⟩ := ha he
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((t.num.toNat+t.den)^2) (by decide : 1<2)
    exact ⟨n,initial_bound hc ht hm (rational_resolved ht.1 hn)⟩
  obtain ⟨n,hn⟩ := strict_resolved (M:=M) (x:=x) he
  exact ⟨n,initial_bound hc hx hp hn⟩

theorem initial_correct (h : Eventual o q initial) : Certificate F q (search o q initial h) := by
  obtain ⟨n,hn⟩ := h
  exact (search_valid hc hx hp (start_window hx) hn ⟨n,hn⟩).1

theorem depth_bound (h : Eventual o q initial) {n : ℕ}
    (hn : Resolved x (F x) M q n) : (search o q initial h).window.depth ≤ n := by
  have ht := (search_valid hc hx hp (start_window hx) (initial_bound hc hx hp hn) h).2
  simpa only [initial,Nat.zero_add] using ht

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.ratio_of_nonneg
#print axioms Kasumi.PressureExact.rational_resolved
#print axioms Kasumi.PressureExact.strict_resolved
#print axioms Kasumi.PressureExact.within_bound
#print axioms Kasumi.PressureExact.initial_bound
#print axioms Kasumi.PressureExact.initial_complete
#print axioms Kasumi.PressureExact.initial_correct
#print axioms Kasumi.PressureExact.depth_bound
