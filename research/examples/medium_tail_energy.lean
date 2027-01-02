import medium_tail_galerkin

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {S : System H} {V : Submodule ℝ H}
    {q v : H} {T t : ℝ} {x : ℝ → State H}

/-- The momentum test by the current velocity is admissible in every trial space. -/
theorem finite_stationary (hx : Galerkin S V q v T x)
    (ht : t ∈ interior (Icc 0 T)) :
    HasDerivAt (fun s => invariant S (x s)) 0 t := by
  obtain ⟨hg,_,hm,_,⟨a,_,hv,ha⟩,hz⟩ := hx.2 t (interior_subset ht)
  change (x t).1 ∈ Good S.L S.b.region at hg
  have hp := stored_rate S.L S.b (q:=fun s => (x s).1) (v:=fun s => (x s).2.1) (t:=t) (by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    obtain ⟨h,_,_,hq,⟨_,_,hd,_⟩,_⟩ := hx.2 s hs
    exact ⟨h,hq,hd.continuousAt⟩)
  have hc := second_rate (second_rate hz)
  unfold invariant energy
  refine (((((metric_rate S.inertia hv).add hp).add (heat_rate hz)).add (first_rate hc)).sub
    (second_rate hc)).congr_deriv ?_
  change bilinear S.inertia a (x t).2.1 + ⟪stress S.L S.b (x t).1,(x t).2.1⟫ +
    heat (changes S (x t).2.1 (x t).2.2) + S.inlet.rev (x t).2.1 - S.inlet.input (x t).2.1 = 0
  rw [stress_work S.L S.b hg,ha (x t).2.1 hm,applied_power,sub_self]

theorem finite_conserved (hx : Galerkin S V q v T x) (ht : t ∈ Icc 0 T) :
    invariant S (x t) = energy S (start q v) := by
  let f := fun s => invariant S (x s)
  have hc : ContinuousOn f (Icc 0 T) := by
    intro s hs
    obtain ⟨hg,_,_,hq,⟨_,_,hv,_⟩,hz⟩ := hx.2 s hs
    have hk := (metric_rate S.inertia hv).continuousAt
    have hp : ContinuousAt (fun t => stored S.L S.b (x t).1) s := (stored_lip S.L S.b hg).at_continuous.comp (f:=fun t => (x t).1) hq.continuousAt
    have hw := second_rate (second_rate hz)
    exact ((((hk.add hp).add (heat_rate hz).continuousAt).add (first_rate hw).continuousAt).sub
      (second_rate hw).continuousAt).continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Icc 0 T)) :=
    fun s hs => (finite_stationary hx hs).differentiableAt.differentiableWithinAt
  have hi := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he : f t = f 0 := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hd
      (fun _ h => (finite_stationary hx h).deriv.le) hi ht ht.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hd
      (fun _ h => (finite_stationary hx h).deriv.ge) hi ht ht.1)
  refine he.trans ?_
  simp [f,invariant,hx.1,start,heat]

theorem finite_ledger (hx : Galerkin S V q v T x) (ht : t ∈ Icc 0 T) :
    Sweep.Balanced (energy S (start q v)) (energy S (x t)) (account (x t).2.2 0) ∧
      Sweep.Nonnegative (account (x t).2.2 0) := by
  obtain ⟨hf,hs,hr⟩ := book_losses (S:=S) hx.1 (fun s hs => (hx.2 s hs).2.2.2.2.2) ht
  refine ⟨?_,hs,hf 0,hf 1,hf 2,hf 3,hr⟩
  have he := finite_conserved hx ht
  simp only [invariant,heat,Fin.sum_univ_four] at he
  simp only [Sweep.Balanced,account]
  linarith only [he]

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.finite_stationary
#print axioms Kasumi.FreeBoundary.Medium.Tail.finite_conserved
#print axioms Kasumi.FreeBoundary.Medium.Tail.finite_ledger
