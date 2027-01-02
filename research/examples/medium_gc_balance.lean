import medium_gc_law

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {S : System H} {P : Potential S} {r : ℝ}
    {q v : H} {T t : ℝ} {x : ℝ → State H}

def balance (P : Potential S) (r : ℝ) (y : State H) :=
  total P r y + heat y.2.2 + y.2.2.2.2.1 - y.2.2.2.2.2

theorem nonnegative (hx : Motion P r q v T x) (ht : t ∈ Icc 0 T) :
    (∀ i, 0 ≤ (x t).2.2.1 i) ∧ 0 ≤ (x t).2.2.2.1 ∧ 0 ≤ (x t).2.2.2.2.1 :=
  book_losses (S:=S) hx.1 (fun s hs => (hx.2 s hs).2.2.2) ht

theorem work_limit (hx : Motion P r q v T x) (ht : t ∈ Icc 0 T) :
    (x t).2.2.2.2.2 ≤ t * S.inlet.cap :=
  book_work_ceiling (S:=S) hx.1 (fun s hs => (hx.2 s hs).2.2.2) ht

variable [CompleteSpace H]

theorem balance_rate (hx : Motion P r q v T x) (ht : t ∈ interior (Icc 0 T)) :
    HasDerivAt (fun s => balance P r (x s)) 0 t := by
  obtain ⟨hg,_,⟨a,hv,ha⟩,hz⟩ := hx.2 t (interior_subset ht)
  have hh : ∀ᶠ s in 𝓝 t, (x s).1 ∈ Good S.L S.b.region ∧
      HasDerivAt (fun u => (x u).1) (x s).2.1 s ∧ ContinuousAt (fun u => (x u).2.1) s := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    obtain ⟨h,hq,⟨_,hd,_⟩,_⟩ := hx.2 s hs
    exact ⟨h,hq,hd.continuousAt⟩
  have hp := stored_rate S.L S.b (q:=fun s => (x s).1) (v:=fun s => (x s).2.1) hh
  have he := P.rate (q:=fun s => (x s).1) (v:=fun s => (x s).2.1) hh
  have hk := ((metric_rate S.inertia hv).add hp).add (he.const_mul r)
  have hc := second_rate (second_rate hz)
  refine (((hk.add (heat_rate hz)).add (first_rate hc)).sub
    (second_rate hc)).congr_deriv ?_
  change bilinear S.inertia a (x t).2.1 + ⟪stress S.L S.b (x t).1,(x t).2.1⟫ +
    r*⟪P.force (x t).1,(x t).2.1⟫ +
    heat (changes S (x t).2.1 (x t).2.2) + S.inlet.rev (x t).2.1 - S.inlet.input (x t).2.1 = 0
  rw [stress_work S.L S.b hg,ha,applied_power,sub_self]

theorem balance_const (hx : Motion P r q v T x) (ht : t ∈ Icc 0 T) :
    balance P r (x t) = total P r (start q v) := by
  let f := fun s => balance P r (x s)
  have hc : ContinuousOn f (Icc 0 T) := by
    intro s hs
    obtain ⟨hg,hq,⟨_,hv,_⟩,hz⟩ := hx.2 s hs
    have hk := (metric_rate S.inertia hv).continuousAt
    have hp : ContinuousAt (fun u => stored S.L S.b (x u).1) s :=
      (stored_lip S.L S.b hg).at_continuous.comp (f:=fun u => (x u).1) hq.continuousAt
    have he : ContinuousAt (fun u => P.value (x u).1) s :=
      (P.locally hg).at_continuous.comp (f:=fun u => (x u).1) hq.continuousAt
    have hw := second_rate (second_rate hz)
    exact (((((hk.add hp).add (continuousAt_const.mul he)).add
      (heat_rate hz).continuousAt).add (first_rate hw).continuousAt).sub
      (second_rate hw).continuousAt).continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Icc 0 T)) :=
    fun s hs => (balance_rate hx hs).differentiableAt.differentiableWithinAt
  have hi := left_mem_Icc.mpr (ht.1.trans ht.2)
  have he : f t = f 0 := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hc hd
      (fun _ h => (balance_rate hx h).deriv.le) hi ht ht.1)
    (monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hc hd
      (fun _ h => (balance_rate hx h).deriv.ge) hi ht ht.1)
  exact he.trans (by simp [f,balance,hx.1,start,heat])

theorem energy_book (hx : Motion P r q v T x) (ht : t ∈ Icc 0 T) :
    Sweep.Balanced (total P r (start q v)) (total P r (x t)) (account (x t).2.2 0) ∧
      Sweep.Nonnegative (account (x t).2.2 0) := by
  obtain ⟨hf,hs,hr⟩ := nonnegative hx ht
  refine ⟨?_,hs,hf 0,hf 1,hf 2,hf 3,hr⟩
  have he := balance_const hx ht
  simp only [balance,heat,Fin.sum_univ_four] at he
  simp only [Sweep.Balanced,account]
  linarith only [he]

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.nonnegative
#print axioms Kasumi.FreeBoundary.Medium.Global.work_limit
#print axioms Kasumi.FreeBoundary.Medium.Global.balance_rate
#print axioms Kasumi.FreeBoundary.Medium.Global.balance_const
#print axioms Kasumi.FreeBoundary.Medium.Global.energy_book
