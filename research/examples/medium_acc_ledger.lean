import medium_acc_power_shear
import medium_acc_bar
import medium_acc_tail

/-! Joint energy accounting per unit transverse area. Index zero is
irreversible shock conversion, the other four are bar losses. Total energy
already includes shock conversion through internal energy. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Material Wave

def wallP (M b : ℝ) (R : ℝ → ℝ) := tailK M*(R b)^2/2

def heatFactor (M b : ℝ) (d : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.cons (Reaction.heat (incident M)) (fun i => d i*(2*b)^5)

def fiveHeat (M b : ℝ) (d : Fin 4 → ℝ) (t : ℝ) (i : Fin 5) :=
  heatFactor M b d i * t^5

def supply (M : ℝ) := M*(M+2*front M)^2/2 + (M+2*front M)/2

def compressionWork (M b : ℝ) (R V : ℝ → ℝ) :=
  (∫ x in (front M)..b, -(tailK M*(R x)^2/2) * deriv V x) +
    Sweep.reversible (incident M)

def axialKinetic (M b : ℝ) (R V : ℝ → ℝ) :=
  ∫ x in (front M)..b, R x*(V x)^2/2

def mechanical (M b : ℝ) (R V : ℝ → ℝ) (L ρl ρs k t : ℝ) :=
  t^6 * axialKinetic M b R V + receiverEnergy b L ρl ρs k t

variable {M b : ℝ} {R V : ℝ → ℝ} {F : Wave.Profile} {L ρl ρs k : ℝ}
  {d : Fin 4 → ℝ} {t : ℝ}

theorem five_total (M b : ℝ) (d : Fin 4 → ℝ) (t : ℝ) :
    ∑ i, fiveHeat M b d t i =
      Reaction.heat (incident M)*t^5 + ∑ i, d i*(2*b*t)^5 := by
  rw [Fin.sum_univ_succ]
  simp only [fiveHeat,heatFactor,Fin.cons_zero,Fin.cons_succ]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by ring)

theorem five_error {A B C : Fin 5 → ℝ} (he : ∀ i, |A i - B i| ≤ C i) :
    |∑ i, A i - ∑ i, B i| ≤ ∑ i, C i := by
  rw [← Finset.sum_sub_distrib,← Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [Real.norm_eq_abs]; exact he i)

theorem heat_window (M b : ℝ) (d : Fin 4 → ℝ) (s t : ℝ) (i : Fin 5) :
    (∫ u in s..t, fiveHeat M b d u i) = heatFactor M b d i * ((t^6-s^6)/6) := by
  have hd (u : ℝ) (_ : u ∈ Set.uIcc s t) :
      HasDerivAt (fun r => heatFactor M b d i * r^6/6) (fiveHeat M b d u i) u := by
    refine ((((hasDerivAt_id' u).pow 6).const_mul _).div_const 6).congr_deriv ?_
    norm_num [fiveHeat]
    ring
  have hc : Continuous (fun u => fiveHeat M b d u i) := by unfold fiveHeat; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

theorem store_factor (M b : ℝ) (R V : ℝ → ℝ) (L ρl ρs k t : ℝ) :
    mechanical M b R V L ρl ρs k t =
      t^6*(axialKinetic M b R V + k*b^3/3) := by
  rw [mechanical,receiver_integral,Bar.q,Bar.speed]
  ring

structure Ledger (M b : ℝ) (R V : ℝ → ℝ) (F : Wave.Profile) (L ρl ρs k : ℝ)
    (d : Fin 4 → ℝ) (t : ℝ) : Prop where
  total : ∀ y z, HasDerivAt (fun s =>
    (∫ x in (front M*s^2)..(b*s^2), amount .energy (stream (tailK M) R V F s x y z)) +
      receiverEnergy b L ρl ρs k s)
    (movingFlux .energy (2*front M*t) (preShock M (front M) t (F (t^4*M,z))) -
      ∑ i, d i*(2*b*t)^5) t
  split : 6*t^5*axialKinetic M b R V + 2*k*b^3*t^5 +
    compressionWork M b R V*t^5 + (∑ i, fiveHeat M b d t i) = supply M*t^5
  positive : ∀ i, 0 < fiveHeat M b d t i
  error : ∀ A C : Fin 5 → ℝ, (∀ i, |A i - fiveHeat M b d t i| ≤ C i) →
    |6*t^5*axialKinetic M b R V + 2*k*b^3*t^5 +
      compressionWork M b R V*t^5 + (∑ i, A i) - supply M*t^5| ≤ ∑ i, C i
  integrated : ∀ s, 0 < s → s < t → 0 < wallP M b R*s^4-2*b*ρl*L →
    mechanical M b R V L ρl ρs k t - mechanical M b R V L ρl ρs k s +
      compressionWork M b R V*((t^6-s^6)/6) +
      (∑ i, ∫ u in s..t, fiveHeat M b d u i) = supply M*((t^6-s^6)/6)

theorem ledger (hM : 1 < M) (h : Resolved M b R V) (hF : Continuous F)
    (hg : GasBudget M (front M) b R V)
    (hr : Receiver b (wallP M b R) L ρl ρs k d t) :
    Ledger M b R V F L ρl ρs k d t := by
  have ht := hr.parameters.2.2.2.2.2.2
  have hb := hr.budget
  unfold wallP at hb
  have he : 6*t^5*axialKinetic M b R V + 2*k*b^3*t^5 +
      compressionWork M b R V*t^5 + (∑ i, fiveHeat M b d t i) = supply M*t^5 := by
    rw [five_total]
    unfold axialKinetic compressionWork supply
    linear_combination t^5 * hg.split + hb
  refine ⟨?_,he,?_,?_,?_⟩
  · intro y z
    have ha := moving_energy hM h.width h.eqs h.sub h.density h.velocity h.wall hg hF ht y z
    refine (ha.add hr.stored).congr_deriv ?_
    linear_combination hb
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mul_pos (Reaction.heat_strict (prescribed hM).1) (pow_pos ht _)
    · simpa only [fiveHeat,heatFactor,Fin.cons_succ,mul_pow,mul_assoc] using hr.dissipation j
  · intro A C hA
    rw [← he,add_sub_add_left_eq_sub]
    exact five_error hA
  · intro s _ _ _
    simp only [fiveHeat,← Finset.sum_mul] at he
    have hcoef : 6*axialKinetic M b R V + 2*k*b^3 + compressionWork M b R V +
        (∑ i, heatFactor M b d i) = supply M := by
      apply mul_right_cancel₀ (pow_ne_zero 5 ht.ne')
      linear_combination he
    simp only [store_factor,heat_window,← Finset.sum_mul]
    linear_combination ((t^6-s^6)/6) * hcoef

/-- Certify the entire physical window with just the earlier pressure
and the later admissible state. Component errors also enclose the
signed mechanical residual when only the heat integrals are replaced. -/
theorem ledger_window {s : ℝ} (hl : Ledger M b R V F L ρl ρs k d t)
    (hr : Receiver b (wallP M b R) L ρl ρs k d t)
    (hs : 0 < s) (hst : s < t) (hp : 0 < wallP M b R*s^4-2*b*ρl*L) :
    (∀ u ∈ Set.Icc s t, Receiver b (wallP M b R) L ρl ρs k d u) ∧
    (∀ i, 0 < ∫ u in s..t, fiveHeat M b d u i) ∧
    ∀ A C : Fin 5 → ℝ, (∀ i, |A i - (∫ u in s..t, fiveHeat M b d u i)| ≤ C i) →
      |mechanical M b R V L ρl ρs k t - mechanical M b R V L ρl ρs k s +
        compressionWork M b R V*((t^6-s^6)/6) + (∑ i, A i) - supply M*((t^6-s^6)/6)| ≤
        ∑ i, C i := by
  obtain ⟨hb,hP,hL,hl',hs',hk,ht⟩ := hr.parameters
  have hd (i) : 0 < d i :=
    pos_of_mul_pos_left (hr.dissipation i) (by positivity)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    refine receiver hb hP hL hl' hs' hk hd ((contact_iff ht).mp hr.contact.2.2)
      (hs.trans_le hu.1) ?_ ?_
    · exact hp.trans_le (sub_le_sub
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hu.1 4) hP.le) le_rfl)
    · exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hs.le.trans hu.1) hu.2 2) hb.le).trans_lt (sub_pos.mp hr.positive)
  · intro i
    rw [heat_window]
    have hi : 0 < heatFactor M b d i := pos_of_mul_pos_left (hl.positive i) (pow_pos ht 5).le
    exact mul_pos hi (div_pos (sub_pos.mpr (pow_lt_pow_left₀ hst hs.le (by decide))) (by norm_num))
  · intro A C hA
    rw [← hl.integrated s hs hst hp,add_sub_add_left_eq_sub]
    exact five_error hA

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.five_total
#print axioms Kasumi.FreeBoundary.Medium.Driven.five_error
#print axioms Kasumi.FreeBoundary.Medium.Driven.heat_window
#print axioms Kasumi.FreeBoundary.Medium.Driven.store_factor
#print axioms Kasumi.FreeBoundary.Medium.Driven.ledger
#print axioms Kasumi.FreeBoundary.Medium.Driven.ledger_window
