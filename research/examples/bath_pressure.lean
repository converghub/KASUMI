import bath_input
import bath_ode

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open scoped NNReal

abbrev History := C(slab, ℝ)
def kinetic (q : ℝ → ℝ) (t : ℝ) := q t ^ 2 / 2
def net (A q : ℝ → ℝ) (t : ℝ) := A t - kinetic q t
def trial (w : History) (t : ℝ) := clip (w (clipAt t))
def push (T : ℝ → ℝ) (t : ℝ) := (∫ s in (0:ℝ)..t, clip (T s)) / 8

variable {q p A T U : ℝ → ℝ} {u v : Flow} {b β t r : ℝ} {g : Profile}

theorem net_cont (ha : Continuous A) (hq : Continuous q) :
    Continuous (net A q) := ha.sub ((hq.pow 2).div_const 2)

theorem trial_cont (w : History) : Continuous (trial w) :=
  continuous_const.max (continuous_const.min (w.continuous.comp clipAt_cont))

theorem net_diff (A : ℝ → ℝ) (hq : q t ∈ slab) (hp : p t ∈ slab) :
    |net A q t - net A p t| ≤ |q t - p t| := by
  rw [net,net,sub_sub_sub_cancel_left,abs_sub_comm,kinetic,kinetic,← sub_div,
    sq_sub_sq,abs_div,abs_mul,abs_of_nonneg (add_nonneg hq.1 hp.1),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hq.2 hp.2) (abs_nonneg (q t - p t))]

theorem trial_diff (A : ℝ → ℝ) (w z : History) (t : ℝ) :
    |net A (trial w) t - net A (trial z) t| ≤ dist w z := by
  refine (net_diff A (q := trial w) (p := trial z) (t := t) (clipped _) (clipped _)).trans
    ((clip_error 0 _ _).trans ?_)
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

theorem push_cont (hc : Continuous T) : Continuous (push T) :=
  (continuous_iff_continuousAt.mpr fun s =>
    (integral_rate (f := fun t => clip (T t))
      (continuous_const.max (continuous_const.min hc)) s).continuousAt).div_const 8

theorem push_range (T : ℝ → ℝ) (ht : t ∈ slab) : push T t ∈ slab := by
  have h₁ := intervalIntegral.integral_nonneg (μ := volume) (f := fun s => clip (T s)) ht.1
    (fun x _ => (clipped _).1)
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => clip (T s)) (a := 0) (b := t) (C := 1)
    (fun s _ => by rw [Real.norm_eq_abs,abs_of_nonneg (clipped _).1]; exact (clipped _).2)
  rw [Real.norm_eq_abs,abs_of_nonneg h₁,sub_zero,abs_of_nonneg ht.1] at h₂
  exact ⟨div_nonneg h₁ (by norm_num),by unfold push; linarith only [h₂,ht.2]⟩

theorem push_error (ht : t ∈ slab) (hc : ContinuousOn T slab) (hd : ContinuousOn U slab)
    (he : ∀ s ∈ slab, |T s - U s| ≤ r) :
    |push T t - push U t| ≤ r / 8 := by
  have hi (G : ℝ → ℝ) (h : ContinuousOn G slab) :
      IntervalIntegrable (fun s => clip (G s)) volume 0 t :=
    ((show Continuous clip from continuous_const.max (continuous_const.min continuous_id)
      ).comp_continuousOn (h.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  have hr : 0 ≤ r := (abs_nonneg _).trans (he t ht)
  rw [push,push,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (integral_error (e := r) ht.1 (hi T hc) (hi U hd)
    (fun s hs => (clip_error 0 _ _).trans (he s ⟨hs.1,hs.2.trans ht.2⟩))).trans ?_
  rw [sub_zero]
  exact mul_le_of_le_one_left hr ht.2

def predict (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (w : History) : Flow :=
  safe (Classical.choose (block_exists hβ hb (net_cont ha (trial_cont w)) hg).exists)

theorem predict_solves (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (w : History) :
    Response b β (net A (trial w)) g (predict hb hβ ha hg w) :=
  fixed_solves hb hβ (net_cont ha (trial_cont w)) hg
    (Classical.choose_spec (block_exists hβ hb (net_cont ha (trial_cont w)) hg).exists)

theorem predict_cont (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (w : History) :
    Continuous (heatIn (net A (trial w)) g (predict hb hβ ha hg w)) :=
  ((net_cont ha (trial_cont w)).add continuous_const).sub (energy_continuous (safe_cont _))

def update (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A) (hg : Initial b g)
    (w : History) : History :=
  ⟨fun t => push (heatIn (net A (trial w)) g (predict hb hβ ha hg w)) t,
    (push_cont (predict_cont hb hβ ha hg w)).comp continuous_subtype_val⟩

theorem update_contracts (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A)
    (hg : Initial b g) : ContractingWith (7/32) (update hb hβ ha hg) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; push_cast; norm_num,LipschitzWith.of_dist_le_mul (fun w z => ?_)⟩
  have he := (response_input hb hβ hg (predict_solves hb hβ ha hg w)
    (predict_solves hb hβ ha hg z) (fun t _ => trial_diff A w z t)).2
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  rw [Real.dist_eq]
  refine (push_error t.property (predict_cont hb hβ ha hg w).continuousOn
    (predict_cont hb hβ ha hg z).continuousOn he).trans ?_
  push_cast
  linarith

end Kasumi.Bath
end
#print axioms Kasumi.Bath.net_cont
#print axioms Kasumi.Bath.trial_cont
#print axioms Kasumi.Bath.net_diff
#print axioms Kasumi.Bath.trial_diff
#print axioms Kasumi.Bath.push_cont
#print axioms Kasumi.Bath.push_range
#print axioms Kasumi.Bath.push_error
#print axioms Kasumi.Bath.predict_solves
#print axioms Kasumi.Bath.predict_cont
#print axioms Kasumi.Bath.update_contracts
