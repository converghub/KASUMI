import sweep_stage

noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic
open Set Filter
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- A schedule is ordered. An arbitrary finite list can interleave node
motions, compressive receiver work and the four dissipative channels.
The relation requires the update equations, not a balance certificate. -/
def Run (M : Mesh ι κ) : List (Stage ι) → Frame ι → Frame ι → Prop
  | [],s,t => t = s
  | b::bs,s,t => ∃ u, Advances M s u b ∧ Run M bs u t

variable {M : Mesh ι κ} {a : ℝ} {s t : Frame ι}

theorem scheduled (hs : Certified M a s) (bs : List (Stage ι)) :
    ∃! t, Run M bs s t := by
  induction bs generalizing s with
  | nil => exact ⟨s,rfl,fun _ h => h⟩
  | cons b bs ih =>
    obtain ⟨u,hu,h₁⟩ := single hs b
    obtain ⟨t,ht,h₂⟩ := ih (conserve hs hu)
    refine ⟨t,⟨u,hu,ht⟩,?_⟩
    rintro y ⟨v,hv,hy⟩
    rw [h₁ v hv] at hy
    exact h₂ y hy

theorem budget (hs : Certified M a s) {bs : List (Stage ι)} (h : Run M bs s t) :
    Certified M a t := by
  induction bs generalizing s with
  | nil => change t = s at h; exact h.symm ▸ hs
  | cons b bs ih =>
    obtain ⟨u,hu,ht⟩ := h
    exact ih (conserve hs hu) ht

def start (q v : ι → ℝ) : Frame ι := ⟨q,⟨v,empty⟩⟩

omit [DecidableEq ι] in
theorem initial {q : ι → ℝ} (h : Valid M q) (v : ι → ℝ) :
    Certified M (total M (start q v)) (start q v) :=
  ⟨h,empty_nonnegative,empty_balance _,rfl⟩

omit [DecidableEq ι] in
/-- Every element keeps a quantitative positive volume. The bound uses
the original energy convention with the ambient constant included. -/
theorem det_floor (h : Certified M a t) (i : κ) :
    0 < a + t.s.book.input ∧ M.p i/(a+t.s.book.input) ≤ jac (gradient M t.q i) := by
  obtain ⟨hv,hn,hb,hd⟩ := h
  let E : κ → Element := fun j =>
    ⟨gradient M t.q j,0,0,M.k j,M.p j,M.hk j,M.hp j,hv j⟩
  have hw := stored_barrier (safe_zero E) i
  have hj (j) : J (E j) 0 = jac (gradient M t.q j) := by simp [J,E,segment]
  have hp : stored E 0 = potential M t.q := by
    simp only [stored,W,hj,segment,zero_smul,add_zero]
    rfl
  rw [hp,hj] at hw
  change M.p i / jac (gradient M t.q i) ≤ potential M t.q at hw
  have hk : 0 ≤ motion M t.s.velocity := by
    apply Finset.sum_nonneg
    intro b _
    exact div_nonneg (mul_nonneg (M.hm b).le (sq_nonneg _)) (by norm_num)
  obtain ⟨hs,hg,hf,hi,hl,hr⟩ := hn
  unfold Balanced total at hb
  have hu : M.p i / jac (gradient M t.q i) ≤ a + t.s.book.input := by
    linarith only [hw,hk,hs,hg,hf,hi,hl,hr,hb,hd]
  have hu' := (div_pos (M.hp i) (hv i)).trans_le hu
  exact ⟨hu',(div_le_iff₀ hu').mpr (by rw [mul_comm]; exact (div_le_iff₀ (hv i)).mp hu)⟩

theorem interval_update {d : Driver} {E : κ → Element} {x w B : ℝ}
    (hx : Solves d E x) (hw : Safe E (d.h*w))
    (hb : |2*d.m*(w-d.v) + d.h*((∑ i, force (E i) (d.h*w)) -
      d.A*Reaction.push (d.U-w))| ≤ B) :
    |w-x/d.h| ≤ B/(2*d.m) ∧
    |(2*w-d.v)-(2*(x/d.h)-d.v)| ≤ B/d.m := by
  have hh := d.hh
  have hm := d.hm
  have he := residual_estimate d hx.1 hw
  rw [hx.2,sub_zero,residual,assembly hw,mul_div_cancel_left₀ _ hh.ne'] at he
  rw [show d.h*w-x = d.h*(w-x/d.h) by field_simp; ring,abs_mul,abs_of_pos hh,
    show 2*d.m*(d.h*w-d.h*d.v)+d.h^2*((∑ i, force (E i) (d.h*w)) -
      d.A*Reaction.push (d.U-w)) = d.h*(2*d.m*(w-d.v) +
      d.h*((∑ i, force (E i) (d.h*w))-d.A*Reaction.push (d.U-w))) by ring,
    abs_mul,abs_of_pos hh] at he
  have ha : 2*d.m*|w-x/d.h| ≤ B := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [he,mul_le_mul_of_nonneg_left hb hh.le]
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 2*d.m),mul_comm]
    exact ha
  · rw [show 2*w-d.v-(2*(x/d.h)-d.v) = 2*(w-x/d.h) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2),le_div_iff₀ hm]
    linarith only [ha]

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.scheduled
#print axioms Kasumi.FreeBoundary.Material.Sweep.budget
#print axioms Kasumi.FreeBoundary.Material.Sweep.initial
#print axioms Kasumi.FreeBoundary.Material.Sweep.det_floor
#print axioms Kasumi.FreeBoundary.Material.Sweep.interval_update
