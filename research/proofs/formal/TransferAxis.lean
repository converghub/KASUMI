import TransferCoefficients

/-! Heat radius, pressure depth and a unique inverse on the entire feasible interval. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}


def axis (a : Range) (N : ℕ) (v : ℝ) := splitRate (chart a v) N

theorem zero_axis (hn : 2≤N) (a : Range) : axis a N a.lo=0 := by
  rw [axis,←pole_value hn]
  exact bare hn a pole

theorem end_axis (a : Range) (N : ℕ) : axis a N a.hi=splitRate a N := by
  rw [axis,exact_chart (b:=a) rfl]

theorem piece (hn : 2≤N) (hv : Admits a v) (hw : Admits a w) (h : v<w) :
    ∃ z, Admits a z ∧ axis a N w-axis a N v=(mass a N w-mass a N v)*pole N z := by
  have h₁ : (chart a w).lo<(chart a w).hi :=
    (lt_of_le_of_lt hv.1 h).trans_eq (end_eq hw).symm
  have h₂ : (chart a v).hi≤(chart a w).hi := by rw [end_eq hv,end_eq hw];exact h.le
  rw [axis,axis,←pole_value hn,←pole_value hn]
  exact two_widths (c:=chart a v) (pole_smooth a _) hn h₁ rfl (sub hw) rfl h₂

theorem growing (hn : 2≤N) (a : Range) : StrictMonoOn (axis a N) (Icc a.lo a.hi) := by
  intro v hv w hw h
  obtain ⟨z,hz,hh⟩ := piece hn (a:=a) hv hw h
  have hg : mass a N v < mass a N w := by
    rw [mass_eq N hv,mass_eq N hw]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀
      (by linarith only [h]) (by linarith only [hv.1]) (by omega)) (by positivity)
  rw [←sub_pos,hh]
  have hp := Buried.positive hz
  exact mul_pos (sub_pos.mpr hg) (by unfold pole; positivity)

theorem both_ends (hn : 2≤N) (hv : Admits a v) :
    axis a N v∈Icc 0 (splitRate a N) := by
  rw [←zero_axis hn a,←end_axis a]
  exact ⟨(growing hn a).monotoneOn (left a) hv hv.1,
    (growing hn a).monotoneOn hv (right a) hv.2⟩

theorem unique_depth (hn : 2≤N) (hr : 0≤r) (hr' : r≤splitRate a N) :
    ∃! v, Admits a v ∧ axis a N v=r := by
  have hc : ContinuousOn (axis a N) (Icc a.lo a.hi) := by
    have he : axis a N=arc a N pole := by funext x; exact (pole_value hn).symm
    rw [he]
    exact curve_cont (heat a N).toResponse
  obtain ⟨v,hv,hh⟩ := intermediate_value_Icc a.valid hc
    (show r∈Icc (axis a N a.lo) (axis a N a.hi) by rw [zero_axis hn,end_axis];exact ⟨hr,hr'⟩)
  exact ⟨v,⟨hv,hh⟩,fun _ hm => (growing hn a).injOn hm.1 hv (hm.2.trans hh.symm)⟩

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.zero_axis
#print axioms Kasumi.Buried.Moment.Higher.Transfer.end_axis
#print axioms Kasumi.Buried.Moment.Higher.Transfer.piece
#print axioms Kasumi.Buried.Moment.Higher.Transfer.growing
#print axioms Kasumi.Buried.Moment.Higher.Transfer.both_ends
#print axioms Kasumi.Buried.Moment.Higher.Transfer.unique_depth
