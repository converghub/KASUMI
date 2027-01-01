import transmission_jump

/-! Incoming shock from the left into a medium at rest. A strict
impedance contrast produces one reflected and one transmitted shock.
Uniqueness is within the pair of compressive Hugoniot curves. -/
noncomputable section
namespace Kasumi.Transmission
open Set

structure Harder (a b : Medium) : Prop where
  density : a.rho ≤ b.rho
  shear : a.mu ≤ b.mu
  strict : a.rho < b.rho ∨ a.mu < b.mu

variable {a b : Medium} {p q : ℝ}

theorem pressure_order (h : Harder a b) (hp : 1 < p) :
    J a p ≤ J b p ∧ (a.mu < b.mu → J a p < J b p) := by
  have ha := stretch_spec a hp.le
  have hb := stretch_spec b hp.le
  have hx := ha.1.1
  have hy : J a p < 1 := (J_falls a (show (1:ℝ) ∈ Ici (1:ℝ) from le_refl (1:ℝ)) hp.le hp).trans_eq (J_base a)
  have hz : 0 < 1 - (J a p)^2 := by nlinarith
  have hs : 0 < 4/3 * J a p * (1 - (J a p)^2) := by positivity
  have hd : pressure b (J a p) - pressure b (J b p) =
      (b.mu-a.mu) * (4/3 * J a p * (1 - (J a p)^2)) := by
    rw [hb.2]
    nth_rw 2 [← ha.2]
    unfold pressure
    ring
  constructor
  · by_contra! hr
    linarith only [hd,mul_nonneg (sub_nonneg.mpr h.shear) hs.le,falling b hb.1 ha.1 hr]
  · intro hk
    by_contra! hr
    linarith only [hd,mul_pos (sub_pos.mpr hk) hs,(falling b).antitoneOn hb.1 ha.1 hr]

theorem impedance (h : Harder a b) (hp : 1 < p) : jump b 1 p < jump a 1 p := by
  obtain ⟨hj,hs⟩ := pressure_order h hp
  have hu := jump_sq a (le_refl 1) hp.le
  have hv := jump_sq b (le_refl 1) hp.le
  rw [J_base] at hu hv
  by_contra! hn
  have hm := sq_le_sq₀ (jump_pos a le_rfl hp).le (jump_pos b le_rfl hp).le |>.mpr hn
  have he := mul_le_mul_of_nonneg_left hm a.density.le
  rcases h.strict with hd|hd
  · linarith only [hu,hv,he,mul_lt_mul_of_pos_right hd
      (sq_pos_of_pos (jump_pos b le_rfl hp)),
      mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hp.le)]
  · linarith only [hu,hv,he,mul_le_mul_of_nonneg_right h.density
      (sq_nonneg (jump b 1 p)),mul_lt_mul_of_pos_left (hs hd) (sub_pos.mpr hp)]

def sumJump (a b : Medium) (p q : ℝ) := jump a p q + jump b 1 q

def Matched (a b : Medium) (p q : ℝ) :=
  p < q ∧ sumJump a b p q = jump a 1 p

theorem sum_rises (a b : Medium) (hp : 1 < p) :
    StrictMonoOn (sumJump a b p) (Ici p) := by
  intro x hx y hy hxy
  exact add_lt_add (jump_rises a hp.le hx hy hxy)
    (jump_rises b le_rfl (hp.le.trans hx) (hp.le.trans hy) hxy)

theorem high_pressure (b : Medium) (hp : 1 < p) (u : ℝ) :
    ∃ r > p, u ≤ jump b 1 r := by
  have hj : 0 < J b 1 - J b p := sub_pos.mpr (J_falls b (show (1:ℝ) ∈ Ici (1:ℝ) from le_refl (1:ℝ)) hp.le hp)
  have hd := b.density
  let x := u^2*b.rho/(J b 1 - J b p)
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x*(J b 1 - J b p) = u^2*b.rho := div_mul_cancel₀ _ hj.ne'
  have hr : p < p+1+x := by linarith
  refine ⟨p+1+x,hr,Real.le_sqrt_of_sq_le ((le_div_iff₀ hd).mpr ?_)⟩
  rw [← he]
  exact mul_le_mul (by linarith) (sub_le_sub_left
    (J_falls b hp.le (hp.le.trans hr.le) hr).le _) hj.le (by linarith)

theorem match_unique (h : Harder a b) (hp : 1 < p) :
    ∃! q, Matched a b p q := by
  obtain ⟨r,hr,hv⟩ := high_pressure b hp (jump a 1 p)
  have hc : ContinuousOn (sumJump a b p) (Icc p r) :=
    ((jump_cont a hp.le).mono Icc_subset_Ici_self).add
      ((jump_cont b le_rfl).mono (fun _ hx => hp.le.trans hx.1))
  have hl : sumJump a b p p < jump a 1 p := by
    simpa only [sumJump,jump_self,zero_add] using impedance h hp
  have hu : jump a 1 p ≤ sumJump a b p r :=
    hv.trans (le_add_of_nonneg_left (jump_pos a hp.le hr).le)
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hr.le hc
    (show jump a 1 p ∈ Icc _ _ from ⟨hl.le,hu⟩)
  have ht : p < q := lt_of_le_of_ne hq.1 (by intro he; rw [← he] at hq'; exact hl.ne hq')
  exact ⟨q,⟨ht,hq'⟩,fun y hy =>
    (sum_rises a b hp).injOn hy.1.le ht.le (hy.2.trans hq'.symm)⟩

theorem stronger_reflection {c : Medium} {r : ℝ} (h : Harder b c)
    (hp : 1 < p) (hq : Matched a b p q) (hr : Matched a c p r) :
    q < r ∧ jump c 1 r < jump b 1 q := by
  have he := impedance h (hp.trans hq.1)
  have hc : q < r := by
    by_contra! hy
    have hm := (sum_rises a c hp).monotoneOn hr.1.le hq.1.le hy
    have hh := hq.2
    rw [hr.2] at hm
    unfold sumJump at hm hh
    linarith only [hm,he,hh]
  have hu := hr.2
  have hv := hq.2
  unfold sumJump at hu hv
  exact ⟨hc,by linarith only [hu,hv,jump_rises a hp.le hq.1.le hr.1.le hc]⟩

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.pressure_order
#print axioms Kasumi.Transmission.impedance
#print axioms Kasumi.Transmission.sum_rises
#print axioms Kasumi.Transmission.high_pressure
#print axioms Kasumi.Transmission.match_unique
#print axioms Kasumi.Transmission.stronger_reflection
