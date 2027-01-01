import sweep_run

noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Reaction

/-- Known before the trajectory is computed. -/
def allowance (U : ℝ) := push (2*|U|+1)*|U| + (2*|U|+1)/2

theorem supply_bound (U w : ℝ) : supply U w ≤ allowance U := by
  by_cases h : U-w ≤ 0
  · rw [supply,(closed h).1,max_eq_right h]
    have hp := mul_nonneg (push_nonneg (2*|U|+1)) (abs_nonneg U)
    unfold allowance
    linarith only [hp,abs_nonneg U]
  have h₀ : 0 < U-w := lt_of_not_ge h
  rw [supply,max_eq_left h₀.le,allowance]
  generalize hz₀ : U-w = r at h₀
  have hr := h₀
  rw [show w = U-r by linarith only [hz₀],
    show push r*(U-r)+r*(1+push r)/2 = push r*(U-r/2)+r/2 by ring]
  have hp := push_nonneg r
  rcases le_total r (2*|U|+1) with hl|hl
  · have hu : U-r/2 ≤ |U| := by linarith only [le_abs_self U,hr]
    exact add_le_add ((mul_le_mul_of_nonneg_left hu hp).trans
        (mul_le_mul_of_nonneg_right (push_mono hl) (abs_nonneg U)))
      (by linarith only [hl])
  have ha : r ≤ push r := by
    rw [push,max_eq_left hr.le]
    exact le_mul_of_one_le_left hr.le (mach_one hr.le)
  have hu : U-r/2 ≤ -(1/2) := by linarith only [le_abs_self U,hl]
  have hz := mul_le_mul_of_nonneg_left hu hp
  have hy := mul_nonneg (push_nonneg (2*|U|+1)) (abs_nonneg U)
  linarith only [hz,ha,hy,abs_nonneg U]

variable {ι κ : Type*}

def limit : Stage ι → ℝ
  | .node b => b.dt*b.area*allowance b.wind
  | .edge _ => 0

variable [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Mesh ι κ} {a : ℝ} {s t : Frame ι}

theorem input_cap {c : Stage ι} (hs : Certified M a s) (h : Advances M s t c) :
    t.s.book.input ≤ s.s.book.input + limit c := by
  cases c with
  | node b =>
    obtain ⟨_,x,_,rfl⟩ := h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (supply_bound b.wind (x/b.dt))
      (mul_nonneg b.step.le b.sign))
  | edge e =>
    have hl := (link_iff _ M.hm e hs.2.1).mp h.2
    rw [hl]
    cases e with
    | mk _ _ _ _ _ _ _ k => cases k <;> simp [limit,exchange,exchanged,combine,dissipate]

theorem scheduled_cap {cs : List (Stage ι)} (hs : Certified M a s) (h : Run M cs s t) :
    t.s.book.input ≤ s.s.book.input + (cs.map limit).sum := by
  induction cs generalizing s with
  | nil =>
    change t = s at h
    simp [h]
  | cons c cs ih =>
    obtain ⟨u,hu,ht⟩ := h
    rw [List.map_cons,List.sum_cons,← add_assoc]
    exact (ih (conserve hs hu) ht).trans (add_le_add (input_cap hs hu) le_rfl)

theorem uniform_floor {q : ι → ℝ} {v : ι → ℝ} (hv : Valid M q)
    {cs : List (Stage ι)} (h : Run M cs (start q v) t) (i : κ) :
    let A := total M (start q v) + (cs.map limit).sum
    0 < A ∧ M.p i/A ≤ jac (gradient M t.q i) := by
  have hs := initial hv v
  have hc := scheduled_cap hs h
  simp only [start,empty,zero_add] at hc
  obtain ⟨hp,hb⟩ := det_floor (budget hs h) i
  have he : total M (start q v)+t.s.book.input ≤ total M (start q v)+(cs.map limit).sum :=
    add_le_add le_rfl hc
  exact ⟨hp.trans_le he,(div_le_div_of_nonneg_left (M.hp i).le hp he).trans hb⟩

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.supply_bound
#print axioms Kasumi.FreeBoundary.Material.Sweep.input_cap
#print axioms Kasumi.FreeBoundary.Material.Sweep.scheduled_cap
#print axioms Kasumi.FreeBoundary.Material.Sweep.uniform_floor
