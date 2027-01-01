import shear_balance
import shear_solution

noncomputable section
namespace Kasumi.Antiplane
open Set

variable {p ρ G l r t : ℝ} {v q : Field} {a b : State} {f : ℝ → ℝ}

theorem stored_nonneg (hρ : 0 < ρ) (hG : 0 < G) (hl : l ≤ r) :
    0 ≤ stored ρ G l r v q t :=
  intervalIntegral.integral_nonneg hl fun _ _ => by unfold energy; positivity

theorem zero_storage (h : Layer ρ G l r v q) (hρ : 0 < ρ) (hG : 0 < G)
    (hl : l < r) (he : stored ρ G l r v q t ≤ 0) {X : ℝ} (hx : X ∈ Icc l r) :
    v t X = 0 ∧ q t X = 0 := by
  have hz : energy ρ G (v t X) (q t X) ≤ 0 := by
    by_contra! hh
    exact (not_lt_of_ge he) (intervalIntegral.integral_pos hl
      (energy_cont h.vel h.stress ρ G t).continuousOn
      (fun _ _ => by unfold energy; positivity) ⟨X,hx,hh⟩)
  unfold energy at hz
  constructor
  · by_contra hn
    exact (not_lt_of_ge hz) (by positivity)
  · by_contra hn
    exact (not_lt_of_ge hz) (by positivity)

theorem zero_initial (ha : Starts f a) (hb : Starts f b) :
    totalStored (diffState a b) 0 = 0 := by
  have hz (l r : ℝ) (v q : Field) (hl : l ≤ r)
      (h : ∀ X ∈ Icc l r, v 0 X = 0 ∧ q 0 X = 0) :
      stored 4 (1/4) l r v q 0 = 0 ∧ stored 2 2 l r v q 0 = 0 := by
    have hh (ρ G : ℝ) : stored ρ G l r v q 0 = ∫ _ in l..r, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hl]
      intro X hx
      simp [energy,(h X hx).1,(h X hx).2]
    simp [hh]
  refine add_eq_zero_iff_of_nonneg (stored_nonneg (by norm_num) (by norm_num) (by norm_num))
    (stored_nonneg (by norm_num) (by norm_num) (by norm_num)) |>.mpr ?_
  constructor
  · refine (hz _ _ _ _ (by norm_num) ?_).1
    intro X hx
    simp [diffState,(ha.1 X hx).1,(ha.1 X hx).2,(hb.1 X hx).1,(hb.1 X hx).2]
  · refine (hz _ _ _ _ (by norm_num) ?_).2
    intro X hx
    simp [diffState,(ha.2 X hx).1,(ha.2 X hx).2,(hb.2 X hx).1,(hb.2 X hx).2]

theorem unique (hp : 0 ≤ p) (ha : Model p a) (ia : Starts f a)
    (hb : Model p b) (ib : Starts f b) : Same a b := by
  intro t ht
  have h := model_sub ha hb
  have hc := contraction hp ha hb ht
  rw [zero_initial ia ib,totalStored] at hc
  have hw := stored_nonneg (v := (diffState a b).u) (q := (diffState a b).q)
    (t := t) (ρ := 4) (G := 1/4) (l := -0.5) (r := 0) (by norm_num) (by norm_num) (by norm_num)
  have hs := stored_nonneg (v := (diffState a b).v) (q := (diffState a b).σ)
    (t := t) (ρ := 2) (G := 2) (l := 0) (r := 1) (by norm_num) (by norm_num) zero_le_one
  constructor
  · intro X hx
    simpa only [diffState,Pi.sub_apply,sub_eq_zero] using
      zero_storage (t := t) h.water (by norm_num) (by norm_num) (by norm_num)
        (by linarith only [hc,hs]) hx
  · intro X hx
    simpa only [diffState,Pi.sub_apply,sub_eq_zero] using
      zero_storage (t := t) h.solid (by norm_num) (by norm_num) zero_lt_one
        (by linarith only [hc,hw]) hx

theorem determined (hp : p ∈ Ioo 1 1.3) (hf : ContDiff ℝ 1 f) (hl : Localized f) :
    Model p (wave p f) ∧ Starts f (wave p f) ∧
    ∀ s, Model p s → Starts f s → Same s (wave p f) := by
  obtain ⟨h,i⟩ := solve_wave hp hf hl
  exact ⟨h,i,fun _ hs hi => unique (zero_lt_one.trans hp.1).le hs hi h i⟩

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.stored_nonneg
#print axioms Kasumi.Antiplane.zero_storage
#print axioms Kasumi.Antiplane.zero_initial
#print axioms Kasumi.Antiplane.unique
#print axioms Kasumi.Antiplane.determined
