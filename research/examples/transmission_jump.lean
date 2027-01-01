import transmission_law

/-! Individual compressive waves at any prestress. The sign of the lost
mechanical work is proved directly from the three-dimensional potential. -/
noncomputable section
namespace Kasumi.Transmission
open Set

def jump (a : Medium) (p q : ℝ) := Real.sqrt ((q-p)*(J a p - J a q)/a.rho)

def speed (a : Medium) (p q : ℝ) := jump a p q / (J a p - J a q)

def loss (a : Medium) (p q : ℝ) :=
  (p+q)/2*(J a p - J a q) - (stored a (J a q) - stored a (J a p))

theorem jump_self (a : Medium) (p : ℝ) : jump a p p = 0 := by simp [jump]

theorem jump_cont (a : Medium) {p : ℝ} (hp : 1 ≤ p) :
    ContinuousOn (jump a p) (Ici p) :=
  (((continuousOn_id.sub continuousOn_const).mul
    (continuousOn_const.sub ((J_cont a).mono (Ici_subset_Ici.mpr hp)))).div_const _).sqrt

theorem jump_rises (a : Medium) {p : ℝ} (hp : 1 ≤ p) :
    StrictMonoOn (jump a p) (Ici p) := by
  intro q hq r hr hqr
  have h := (J_falls a).antitoneOn hp (hp.trans hq) hq
  have h' := J_falls a (hp.trans hq) (hp.trans hr) hqr
  have hm := a.density
  have hx := sub_nonneg.mpr (show p ≤ q from hq)
  have hy := sub_nonneg.mpr h
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_nonneg_of_pos
    (sub_lt_sub_right hqr p) (sub_lt_sub_left h' _).le hx
    (sub_pos.mpr (h'.trans_le h))) hm

theorem jump_pos (a : Medium) {p q : ℝ} (hp : 1 ≤ p) (h : p < q) :
    0 < jump a p q := by
  simpa only [jump_self] using jump_rises a hp (le_refl p) h.le h

theorem jump_sq (a : Medium) {p q : ℝ} (hp : 1 ≤ p) (h : p ≤ q) :
    a.rho * (jump a p q)^2 = (q-p)*(J a p-J a q) := by
  have hm := a.density
  have hn := mul_nonneg (sub_nonneg.mpr h)
    (sub_nonneg.mpr ((J_falls a).antitoneOn hp (hp.trans h) h))
  rw [jump,Real.sq_sqrt (div_nonneg hn hm.le)]
  field_simp

theorem rankine_hugoniot (a : Medium) {p q : ℝ} (hp : 1 ≤ p) (h : p < q) :
    0 < speed a p q ∧ speed a p q * (J a p - J a q) = jump a p q ∧
    speed a p q * (a.rho * jump a p q) = q-p := by
  have hj := sub_pos.mpr (J_falls a hp (hp.trans h.le) h)
  refine ⟨div_pos (jump_pos a hp h) hj,div_mul_cancel₀ _ hj.ne',?_⟩
  unfold speed
  field_simp
  linarith only [jump_sq a hp h.le]

theorem loss_formula (a : Medium) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    loss a p q = (J a p - J a q)^3 *
      (1/(2*(J a p)^2*(J a q)^2) - a.mu/3*(J a p + J a q)) := by
  obtain ⟨⟨hx,_⟩,hx'⟩ := stretch_spec a hp
  obtain ⟨⟨hy,_⟩,hy'⟩ := stretch_spec a hq
  unfold loss
  nth_rw 1 [← hx',← hy']
  unfold pressure stored
  field_simp
  ring

theorem dissipates (a : Medium) (hc : 4*a.mu ≤ 3) {p q : ℝ} (hp : 1 ≤ p) (h : p < q) :
    0 < loss a p q := by
  rw [loss_formula a hp (hp.trans h.le)]
  have hj := J_falls a hp (hp.trans h.le) h
  obtain ⟨hx,hx'⟩ := (stretch_spec a hp).1
  obtain ⟨hy,hy'⟩ := (stretch_spec a (hp.trans h.le)).1
  have hu : 1/2 ≤ 1/(2*(J a p)^2*(J a q)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      2*(J a p)^2*(J a q)^2 ≤ 2*1*1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.le hx') (by norm_num))
          (pow_le_one₀ hy.le hy') (sq_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hv := mul_lt_mul_of_pos_right (show J a p + J a q < 2 by linarith) (by norm_num : (0:ℝ) < 3)
  have hw := mul_le_mul_of_nonneg_right hc (add_nonneg hx.le hy.le)
  exact mul_pos (pow_pos (sub_pos.mpr hj) 3) (by linarith only [hu,hv,hw])

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.jump_self
#print axioms Kasumi.Transmission.jump_cont
#print axioms Kasumi.Transmission.jump_rises
#print axioms Kasumi.Transmission.jump_pos
#print axioms Kasumi.Transmission.jump_sq
#print axioms Kasumi.Transmission.rankine_hugoniot
#print axioms Kasumi.Transmission.loss_formula
#print axioms Kasumi.Transmission.dissipates
