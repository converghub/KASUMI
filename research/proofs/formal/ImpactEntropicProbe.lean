import ImpactEntropicBlind

/-! A joined nonnegative C¹ test that vanishes at and after first
contact. It isolates the incident shock, without a discontinuous
time cutoff or a subtraction of the common downstream terms. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo Wedge MeasureTheory

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T} {d : Setup}

def early (u : Window S) (j : Bool) (z : X) := Entropy.ramp (-(z 0)) * probe u j z

theorem early_smooth (u : Window S) (j : Bool) : ContDiff ℝ 1 (early u j) :=
  (Entropy.ramp_smooth.comp (contDiff_apply ℝ ℝ (0 : Slot)).neg).mul (probe_smooth u j)

theorem early_joined (u : Window S) : Joined (early u) := by
  intro z
  rw [early,early,probe_joined u z]
  rfl

theorem early_zero (u : Window S) : OuterZero u (early u) := by
  intro j z hz
  rw [early,probe_zero u j z hz,mul_zero]

theorem early_nonneg (u : Window S) (j : Bool) (z : X) : 0 ≤ early u j z :=
  mul_nonneg (sq_nonneg _) (probe_nonneg u j z)

theorem early_late (u : Window S) (j : Bool) {z : X} (ht : 0 ≤ z 0) : early u j z = 0 := by
  simp [early,Entropy.ramp,max_eq_left (neg_nonpos.mpr ht)]

theorem early_span (u : Window S) (j : Bool) {l : ℝ} (hl : 0 ≤ l) (r : ℝ) (L : Line) :
    span l r L (early u j) = 0 := by
  unfold span
  have hi : (∫ _ : Vec in footprint l r, (0:ℝ)) = 0 := by simp
  rw [←hi]
  apply setIntegral_congr_fun (show MeasurableSet (footprint l r) from measurableSet_Icc)
  intro z hz
  exact early_late u j (hl.trans ((footprint_iff z).mp hz).1.1)

theorem early_weight (ha : Fits o a) (hs : S.gas = incident o a) (u : Window S) :
    0 < incidentWeight o u.start (early u) := by
  have hx : S.gas.s = o.speed := (congrArg Incident.s hs).trans ha.s
  obtain ⟨t,ht,he⟩ := exists_between u.early
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  have hp (j : Bool) : 0 < span u.start 0 (path 0 0 S.gas.s) (early u j) := by
    apply span_positive_at _ (early_smooth u j).continuous (early_nonneg u j) ![t,1/2,1/2]
      ⟨ht,he⟩ hh hh
    apply mul_pos ((Entropy.ramp_pos _).mpr (neg_pos.mpr he))
    refine probe_pos u j ⟨ht,he.trans (S.time_pos.trans u.late),?_,?_,hh.1,hh.2,hh⟩
    · change u.left < pos (path 0 0 S.gas.s) t
      rw [path_pos,zero_add,sub_zero]
      exact u.initial.trans_lt (mul_lt_mul_of_pos_left ht S.gas.speed_pos)
    change pos (path 0 0 S.gas.s) t < u.right
    rw [path_pos,zero_add,sub_zero]
    exact (mul_neg_of_pos_of_neg S.gas.speed_pos he).trans (S.deep.trans u.right_gt)
  rw [incidentWeight,←hx]
  exact mul_pos zero_lt_two (add_pos (hp false) (hp true))

theorem early_heat (ha : Fits o a) (hs : S.gas = incident o a) (u : Window S) (d : Setup) :
    Solution.heating d u (early u) 0 = incidentWeight o u.start (early u) * a.heat o.d := by
  have hx : S.gas.s = o.speed := (congrArg Incident.s hs).trans ha.s
  change 2 * both (fun j => u.heat (early u j)) = _
  have h₀ : (0:ℝ) ≤ 0 := le_rfl
  simp only [incidentWeight,both,u.localization,early_span u _ h₀,early_span u _ S.time_pos.le,
    add_zero,zero_mul,hx]
  simp only [hs,incident]
  ring

theorem early_same (w : Shared u v) : early u = early v := by
  funext j z
  rw [early,early,w.probe_eq]

theorem early_ratio (q : Aligned d o a b u v) {r : ℝ} (h : r*a.heat o.d < b.heat o.d) :
    0 < Solution.heating d u (early u) 0 ∧
    r*Solution.heating d u (early u) 0 < Solution.heating d v (early u) 0 := by
  have hp := early_weight q.first q.gas u
  rw [early_heat q.first q.gas,early_same q.shared,early_heat q.second q.other,
    ←q.shared.start,←early_same q.shared,mul_left_comm r]
  exact ⟨mul_pos hp (a.heat_pos o.rise),mul_lt_mul_of_pos_left h hp⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.early_smooth
#print axioms Kasumi.Impact.Entropic.early_joined
#print axioms Kasumi.Impact.Entropic.early_zero
#print axioms Kasumi.Impact.Entropic.early_nonneg
#print axioms Kasumi.Impact.Entropic.early_late
#print axioms Kasumi.Impact.Entropic.early_span
#print axioms Kasumi.Impact.Entropic.early_weight
#print axioms Kasumi.Impact.Entropic.early_heat
#print axioms Kasumi.Impact.Entropic.early_same
#print axioms Kasumi.Impact.Entropic.early_ratio
