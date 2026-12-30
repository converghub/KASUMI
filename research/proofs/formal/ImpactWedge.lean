import ImpactWedgeTrace

/-! Piola transport to the reference box and the weak balance on the physical
wedge. The chart need not be one-to-one at a collision time. -/
noncomputable section
namespace Kasumi.Impact.Wedge
open Coupled MeasureTheory Finset

def offset (l r : Line) : Scalar := fun z =>
  pos l (z 0) + width l r (z 0) * z 1 - z 1

def speed (l r : Line) (u : ℝ) := l.s + (r.s-l.s) * u

def box {a b : ℝ} (hab : a ≤ b) : Chart.Box where
  a := ![a,0,0,0]
  b := ![b,1,1,1]
  le := by
    intro i
    fin_cases i <;> simp [hab]
  axis := 0

variable {a b : ℝ} {l r : Line} {C : Current} {φ : Scalar}

theorem offset_smooth (l r : Line) : ContDiff ℝ 2 (offset l r) := by
  have h (L : Line) : ContDiff ℝ 2 (fun z : X => pos L (z 0)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))
  exact ((h l).add (((h r).sub (h l)).mul (contDiff_apply ℝ ℝ (1 : Slot)))).sub
    (contDiff_apply ℝ ℝ (1 : Slot))

theorem offset_rate (l r : Line) (z : X) (k : Slot) :
    dx k (offset l r) z = speed l r (z 1) * basis k 0 +
      (width l r (z 0)-1) * basis k 1 := by
  have d (j : Slot) := ((hasDerivAt_id' (0 : ℝ)).mul_const (basis k j)).const_add (z j)
  have e (L : Line) := ((d 0).const_mul L.s).const_add L.x
  apply (along ((offset_smooth l r).differentiable (by norm_num) z) k).unique
  apply (((e l).add (((e r).sub (e l)).mul (d 1))).sub (d 1)).congr_deriv
  unfold speed width pos
  ring

theorem warp_eq (l r : Line) (z : X) : Chart.warp 1 (offset l r) z = chart l r z := by
  funext i
  fin_cases i <;> simp +decide [Chart.warp,chart,offset,basis,Pi.single_apply]

theorem weight_eq (l r : Line) (z : X) :
    Chart.weight 1 (offset l r) z = width l r (z 0) := by
  simp +decide [Chart.weight,offset_rate,basis,Pi.single_apply]

theorem pull_normal (l r : Line) (C : Current) (z : X) :
    Chart.pull 1 (offset l r) C 1 z = through C (speed l r (z 1)) (chart l r z) := by
  simp +decide [Chart.pull,Chart.correction,weight_eq,offset_rate,warp_eq,
    Fin.sum_univ_four,basis,Pi.single_apply,through]
  ring

theorem pull_other (l r : Line) (C : Current) (z : X) {k : Slot} (hk : k ≠ 1) :
    Chart.pull 1 (offset l r) C k z = width l r (z 0) * C k (chart l r z) := by
  simp [Chart.pull,weight_eq,warp_eq,basis,Pi.single_eq_of_ne hk]

theorem plane_time (hab : a ≤ b) :
    Chart.plane (box hab) 0 = volume.restrict (Set.Icc (0 : Vec) 1) := by
  have u : (box hab).a ∘ (0 : Slot).succAbove = (0 : Vec) := by
    funext i
    fin_cases i <;> rfl
  have v : (box hab).b ∘ (0 : Slot).succAbove = (1 : Vec) := by
    funext i
    fin_cases i <;> rfl
  rw [Chart.plane,u,v]

theorem plane_space (hab : a ≤ b) {k : Slot} (hk : k ≠ 0) :
    Chart.plane (box hab) k = volume.restrict (footprint a b) := by
  have u : (box hab).a ∘ k.succAbove = ![a,0,0] := by
    fin_cases k
    · contradiction
    all_goals funext i; fin_cases i <;> rfl
  have v : (box hab).b ∘ k.succAbove = ![b,1,1] := by
    fin_cases k
    · contradiction
    all_goals funext i; fin_cases i <;> rfl
  rw [Chart.plane,u,v,footprint]

theorem time_flux (hab : a ≤ b) (l r : Line) (C : Current) (t : X) :
    Chart.flux (box hab) (Chart.pull 1 (offset l r) C) 0 t =
      slice (t 0) (pos l (t 0)) (pos r (t 0)) C := by
  rw [Chart.flux,plane_time]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  rw [Chart.edge,pull_other _ _ _ _ (by decide : (0 : Slot) ≠ 1)]
  rfl

theorem normal_flux (hab : a ≤ b) (l r : Line) (C : Current) (t : X) (L : Line)
    (h : t 1 = 0 ∧ L = l ∨ t 1 = 1 ∧ L = r) :
    Chart.flux (box hab) (Chart.pull 1 (offset l r) C) 1 t = face a b L C := by
  rw [Chart.flux,plane_space _ (by decide : (1 : Slot) ≠ 0)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have e (v : ℝ) : (1 : Slot).insertNth (α := fun _ => ℝ) v y = ![y 0,v,y 1,y 2] := by
    funext i
    fin_cases i <;> rfl
  rw [Chart.edge,pull_normal,e]
  rcases h with ⟨hv,rfl⟩|⟨hv,rfl⟩ <;>
    simp [hv,speed,chart,width,location]

theorem side_flux (hab : a ≤ b) (l r : Line) (C : Current) (t : X) {k : Slot}
    (hk : k = 2 ∨ k = 3) :
    Chart.flux (box hab) (Chart.pull 1 (offset l r) C) k t = side a b l r C k (t k) := by
  have h₀ : k ≠ 0 := by rcases hk with rfl|rfl <;> decide
  have h₁ : k ≠ 1 := by rcases hk with rfl|rfl <;> decide
  rw [Chart.flux,plane_space _ h₀]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  rw [Chart.edge,pull_other _ _ _ _ h₁]
  rcases hk with rfl|rfl <;> rfl

theorem wall_flux (hab : a ≤ b) (l r : Line) (C : Current) :
    Chart.wall (box hab) (Chart.pull 1 (offset l r) C) = walls a b l r C := by
  have e : (univ.erase (0 : Slot)).erase (Chart.dir (box hab)) = {2,3} := by
    change (univ.erase (0 : Slot)).erase 1 = {2,3}
    decide
  rw [Chart.wall,e,sum_insert (by decide),sum_singleton]
  rw [side_flux _ _ _ _ _ (.inl rfl),side_flux _ _ _ _ _ (.inl rfl),
    side_flux _ _ _ _ _ (.inr rfl),side_flux _ _ _ _ _ (.inr rfl)]
  rfl

theorem divergence_cont (hc : ∀ k, ContDiff ℝ 1 (C k)) : Continuous (divergence C) :=
  continuous_finset_sum univ fun k _ =>
    ((hc k).continuous_fderiv le_rfl).clm_apply continuous_const

theorem pulled_rate (l r : Line) (hc : ∀ k, ContDiff ℝ 1 (C k)) :
    divergence (Chart.pull 1 (offset l r) C) =
      fun z => width l r (z 0) * divergence C (chart l r z) := by
  funext z
  rw [Chart.piola (offset_smooth l r).contDiffAt
    (fun k => (hc k).differentiable le_rfl _),weight_eq,warp_eq]

theorem gauss (hab : a ≤ b) (ho : Ordered a b l r) (hc : ∀ k, ContDiff ℝ 1 (C k)) :
    bulk a b l r (divergence C) =
    slice b (pos l b) (pos r b) C - slice a (pos l a) (pos r a) C +
      (face a b r C - face a b l C) + walls a b l r C := by
  have hd := divergence_cont hc
  have hi : Integrable (divergence (Chart.pull 1 (offset l r) C)) (Chart.cube (box hab)) := by
    rw [pulled_rate l r hc]
    have h : Continuous (fun z : X => width l r (z 0)) := by unfold width pos; fun_prop
    exact (h.mul (hd.comp (chart_cont l r))).integrableOn_Icc
  rw [bulk_change ho hd,←pulled_rate l r hc]
  change (∫ z, divergence (Chart.pull 1 (offset l r) C) z ∂Chart.cube (box hab)) = _
  rw [Chart.gauss (box hab) _ (fun z _ => Chart.pulled_diff (offset_smooth l r).contDiffAt
    (fun k => (hc k).differentiable le_rfl _)) hi,time_flux,time_flux,wall_flux]
  rw [show Chart.dir (box hab) = 1 from rfl,
    normal_flux _ _ _ _ _ r (.inr ⟨rfl,rfl⟩),normal_flux _ _ _ _ _ l (.inl ⟨rfl,rfl⟩)]
  rfl

theorem weak (hab : a ≤ b) (ho : Ordered a b l r) (hc : ∀ k, ContDiff ℝ 1 (C k))
    (hd : ∀ z, divergence C z = 0) (hp : ContDiff ℝ 1 φ) :
    bulk a b l r (work φ C) =
    slice b (pos l b) (pos r b) (test φ C) - slice a (pos l a) (pos r a) (test φ C) +
      (face a b r (test φ C) - face a b l (test φ C)) + walls a b l r (test φ C) := by
  have e : divergence (test φ C) = work φ C := by
    funext z
    rw [test_rate hc hp,hd,mul_zero,zero_add]
  rw [←e]
  exact gauss hab ho (test_contDiff hc hp)

end Kasumi.Impact.Wedge
#print axioms Kasumi.Impact.Wedge.offset_smooth
#print axioms Kasumi.Impact.Wedge.offset_rate
#print axioms Kasumi.Impact.Wedge.warp_eq
#print axioms Kasumi.Impact.Wedge.weight_eq
#print axioms Kasumi.Impact.Wedge.pull_normal
#print axioms Kasumi.Impact.Wedge.pull_other
#print axioms Kasumi.Impact.Wedge.plane_time
#print axioms Kasumi.Impact.Wedge.plane_space
#print axioms Kasumi.Impact.Wedge.time_flux
#print axioms Kasumi.Impact.Wedge.normal_flux
#print axioms Kasumi.Impact.Wedge.side_flux
#print axioms Kasumi.Impact.Wedge.wall_flux
#print axioms Kasumi.Impact.Wedge.divergence_cont
#print axioms Kasumi.Impact.Wedge.pulled_rate
#print axioms Kasumi.Impact.Wedge.gauss
#print axioms Kasumi.Impact.Wedge.weak
