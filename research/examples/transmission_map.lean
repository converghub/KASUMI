import transmission_join

/-! Reconstruct a continuous placement from the same jumps. Increasing
placement follows from positive stretches and ordering, including
coincident fronts. No bound on the number of waves is used. -/
noncomputable section
namespace Kasumi.Transmission
open Set

def ramp (x z : ℝ) := max (x-z) 0

def place (l : Trace) (fs : List Front) (t x : ℝ) :=
  stretch l*x + l.u*t + weighted stretch (ramp x) fs t

theorem stretch_pos (l : Trace) : 0 < stretch l := by
  by_cases h : 1 ≤ l.p
  · exact (stretch_spec l.m h).1.1
  · simp [stretch,J,h]

theorem ramp_width {x y : ℝ} (h : x ≤ y) (z : ℝ) :
    0 ≤ ramp y z - ramp x z ∧ ramp y z - ramp x z ≤ y-x := by
  unfold ramp
  constructor
  · exact sub_nonneg.mpr (max_le_max (sub_le_sub_right h _) le_rfl)
  · by_cases hz : z ≤ x
    · rw [max_eq_left (sub_nonneg.mpr hz),max_eq_left (sub_nonneg.mpr (hz.trans h))]
      linarith
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hz))]
      rw [sub_zero]
      exact max_le (by linarith) (sub_nonneg.mpr h)

theorem width_decreases {x y z w : ℝ} (h : x ≤ y) (hz : z ≤ w) :
    ramp y w - ramp x w ≤ ramp y z - ramp x z := by
  by_cases hx : z ≤ x
  · refine (ramp_width h w).2.trans ?_
    unfold ramp
    rw [max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr (hx.trans h))]
    linarith
  · have ha := le_of_not_ge hx
    unfold ramp
    rw [max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr (ha.trans hz)),
      sub_zero,sub_zero]
    exact max_le_max (sub_le_sub_left hz _) le_rfl

theorem margin {fs : List Front} {l r : Trace} (hc : joined l r fs)
    {t z : ℝ} (ho : ordered t z fs) {x y : ℝ} (h : x ≤ y)
    {D : ℝ} (hd : ramp y z - ramp x z ≤ D) :
    0 ≤ stretch l*D + weighted stretch (ramp y) fs t - weighted stretch (ramp x) fs t ∧
    (0 < D → 0 < stretch l*D + weighted stretch (ramp y) fs t -
      weighted stretch (ramp x) fs t) := by
  induction fs generalizing l z D with
  | nil =>
    simp only [weighted,List.map_nil,List.sum_nil,add_zero,sub_zero]
    exact ⟨mul_nonneg (stretch_pos l).le ((ramp_width h z).1.trans hd),mul_pos (stretch_pos l)⟩
  | cons f fs ih =>
    rw [joined] at hc
    rw [ordered] at ho
    obtain ⟨rfl',hj⟩ := hc
    subst l
    let e := ramp y (point f t) - ramp x (point f t)
    have he : e ≤ D := (width_decreases h ho.1).trans hd
    have hi := ih hj ho.2 (show e ≤ e from le_rfl)
    have ha := mul_nonneg (stretch_pos f.l).le (sub_nonneg.mpr he)
    have eq :
        stretch f.l*D + weighted stretch (ramp y) (f::fs) t - weighted stretch (ramp x) (f::fs) t =
        stretch f.l*(D-e) + (stretch f.r*e + weighted stretch (ramp y) fs t -
          weighted stretch (ramp x) fs t) := by
      simp only [weighted,List.map_cons,List.sum_cons,e]
      ring
    rw [eq]
    refine ⟨add_nonneg ha hi.1,fun hD => ?_⟩
    rcases he.eq_or_lt with heq|hlt
    · exact add_pos_of_nonneg_of_pos ha (hi.2 (heq.symm ▸ hD))
    · exact add_pos_of_pos_of_nonneg (mul_pos (stretch_pos _) (sub_pos.mpr hlt)) hi.1

theorem increasing {fs : List Front} {l r : Trace} (hc : joined l r fs)
    {t z : ℝ} (ho : ordered t z fs) : StrictMono (place l fs t) := by
  intro x y h
  have hm := (margin hc ho h.le (ramp_width h.le z).2).2 (sub_pos.mpr h)
  unfold place
  linarith only [hm]

theorem place_cont (l : Trace) (fs : List Front) :
    Continuous (fun z : ℝ × ℝ => place l fs z.1 z.2) := by
  have hw : Continuous (fun z : ℝ × ℝ => weighted stretch (ramp z.2) fs z.1) := by
    induction fs with
    | nil => exact continuous_const (y := (0:ℝ))
    | cons f fs ih =>
      exact (show Continuous (fun z : ℝ × ℝ =>
        (stretch f.r - stretch f.l) * ramp z.2 (point f z.1)) by
          unfold ramp point; fun_prop).add ih
  exact ((continuous_const.mul continuous_snd).add (continuous_const.mul continuous_fst)).add hw

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.stretch_pos
#print axioms Kasumi.Transmission.ramp_width
#print axioms Kasumi.Transmission.width_decreases
#print axioms Kasumi.Transmission.margin
#print axioms Kasumi.Transmission.increasing
#print axioms Kasumi.Transmission.place_cont
