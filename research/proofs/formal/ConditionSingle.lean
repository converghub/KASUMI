import ConditionShift

/-! A directed interval may converge to a root of arbitrary multiplicity. Rolle's theorem and a common-root test certify that a sufficiently small box contains only one distinct root. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}

def clearOf (p : Pol) (I : Box ℚ) :=
  bright p I || bright (scale (-1) p) I || (!crossing p I && localized p I)
def Single (p : Pol) (I : Box ℚ) :=
  ∀ x ∈ interval I, ∀ y ∈ interval I, E p x=0 → E p y=0 → x=y

def isolate (I : Box ℚ) : ℕ → Pol → Bool
  | 0, _ => false
  | k+1, p =>
    let v := slope p
    clearOf v I || (meet I [p,v] && isolate I k v)

theorem clear_sound (hc : clearOf p I=true) (hx : x∈interval I) : E p x≠0 := by
  rw [clearOf,Bool.or_eq_true] at hc
  rcases hc with h|h
  · rw [Bool.or_eq_true] at h
    rcases h with h|h
    · exact (bright_pos h hx).ne'
    have hd : E p x<0 := by simpa [scaled] using bright_pos h hx
    exact hd.ne
  rw [Bool.and_eq_true] at h
  exact localized_sound h.2 hx

theorem clear_stable (hf : Focus B z) (he : E p z≠0) :
    ∀ᶠ k in atTop, clearOf p (B k)=true := by
  rcases lt_or_gt_of_ne he with h|h
  · have hh : 0<E (scale (-1) p) z := by simpa [scaled] using h
    exact (bright_eventual _ hf hh).mono fun _ hh => by simp [clearOf,hh]
  exact (bright_eventual p hf h).mono fun _ hh => by simp [clearOf,hh]

theorem rolle_between (hx : x∈interval I) (hy : y∈interval I) (hne : x≠y)
    (ha : E p x=0) (hb : E p y=0) :
    ∃ z∈interval I, E (slope p) z=0 ∧ z≠x ∧ z≠y := by
  wlog h : x<y generalizing x y
  · obtain ⟨z,hz,h₁,h₂,h₃⟩ := this hy hx hne.symm hb ha (lt_of_le_of_ne (not_lt.mp h) hne.symm)
    exact ⟨z,hz,h₁,h₃,h₂⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ h (continuous_E p).continuousOn
    (fun z _ => differentiates p z)
  exact ⟨z,⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩,
    by simpa [ha,hb] using he,hz.1.ne',hz.2.ne⟩

theorem isolate_sound (hk : isolate I k p=true) : Single p I := by
  induction k generalizing p with
  | zero => contradiction
  | succ k ih =>
    intro x hx y hy ha hb
    by_contra hne
    obtain ⟨z,hz,hd,hx',_⟩ := rolle_between hx hy hne ha hb
    rw [isolate,Bool.or_eq_true,Bool.and_eq_true] at hk
    rcases hk with hh|⟨hm,hu⟩
    · exact clear_sound hh hz hd
    obtain ⟨w,hw,hc⟩ := meet_sound (box_order hx) hm
    have hv : E (slope p) w=0 := hc _ (by simp)
    have hp : E p w=0 := hc _ (by simp)
    obtain rfl := ih hu z hz w hw hd hv
    obtain ⟨t,ht,hd',hz',_⟩ := rolle_between hz hx hx' hp ha
    exact hz' (ih hu t ht z hz hd' hd)

theorem isolate_stable (hf : Focus B z) (k : ℕ) (hn : p.length≤k)
    (hp : leading p) (he : E p z=0) :
    ∀ᶠ i in atTop, isolate (B i) k p=true := by
  induction k generalizing p with
  | zero =>
    obtain rfl : p=[] := List.length_eq_zero_iff.mp (by omega)
    simp [leading] at hp
  | succ k ih =>
    by_cases hd : E (slope p) z=0
    · have hl : leading (slope p) := by
        cases p with
        | nil => simp [leading] at hp
        | cons a p =>
          cases p with
          | nil => simp [leading] at hp; simp [E,hp] at he
          | cons b q =>
            simp only [leading] at hp
            rw [Fiber.slope,leading]
            exact mul_ne_zero hp (by positivity)
      have hh : Zeros [p,slope p] z := by simp [Zeros,he,hd]
      have hn' : (slope p).length≤k := by rw [slope_length]; omega
      filter_upwards [meet_finds hf hh,ih hn' hl hd] with i hm ht
      simp [isolate,hm,ht]
    filter_upwards [clear_stable hf hd] with i ht
    simp [isolate,ht]

end Kasumi.Condition
#print axioms Kasumi.Condition.clear_sound
#print axioms Kasumi.Condition.clear_stable
#print axioms Kasumi.Condition.rolle_between
#print axioms Kasumi.Condition.isolate_sound
#print axioms Kasumi.Condition.isolate_stable
