import medium_gc_balance

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {S : System H} {P : Potential S} {r : ℝ} {q v : H} {T b t : ℝ}
    {x : ℝ → State H}

def allowance (P : Potential S) (r : ℝ) (q v : H) (T : ℝ) :=
  total P r (start q v) + T * S.inlet.cap

def velocityBound (P : Potential S) (r : ℝ) (q v : H) (T : ℝ) :=
  Real.sqrt (2 * allowance P r q v T / S.inertia.c)

variable [CompleteSpace H]

theorem controls (hr : 0 ≤ r) (hx : Motion P r q v b x) (ht : t ∈ Icc 0 b) (hT : b ≤ T) :
    ‖(x t).2.1‖ ≤ velocityBound P r q v T ∧ heat (x t).2.2 ≤ allowance P r q v T ∧
    r * P.value (x t).1 ≤ allowance P r q v T := by
  obtain ⟨hl,hs,hrev⟩ := nonnegative hx ht
  have hh : 0 ≤ heat (x t).2.2 := add_nonneg (Finset.sum_nonneg (fun i _ => hl i)) hs
  have hp := stored_nonneg S.L S.b (hx.2 t ht).1
  have ha := mul_nonneg hr (P.nonneg (hx.2 t ht).1)
  have hk := positive_form S.inertia (x t).2.1
  have hw := (work_limit hx ht).trans (mul_le_mul_of_nonneg_right
    (ht.2.trans hT) S.inlet.cap_nonneg)
  have h := balance_const hx ht
  unfold balance total energy at h
  unfold velocityBound allowance total energy
  have h0 := mul_nonneg S.inertia.pos.le (sq_nonneg ‖(x t).2.1‖)
  refine ⟨?_,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ S.inertia.pos).mpr
    rw [mul_comm _ S.inertia.c]
    linarith only [hp,hk,hh,hrev,hw,h,ha]
  · linarith only [hp,hk,hrev,hw,h,h0,ha]
  · linarith only [hp,hk,hh,hrev,hw,h,h0]

def internal (P : Potential S) (r : ℝ) (q : H) :=
  stress S.L S.b q + r • P.force q

theorem internal_lip (P : Potential S) (r : ℝ) (a : H) (ha : a ∈ Good S.L S.b.region) :
    NearLip (internal P r) a :=
  (stress_lip S.L S.b ha).add ((NearLip.const r).smul (P.regular ha))

theorem bounded_flow (P : Potential S) (r : ℝ) (C M V : ℝ) {y : State H}
    (hv : ‖y.2.1‖ ≤ V) (hw : ‖applied S y.2.1 y.2.2‖ ≤ C)
    (hz : ‖changes S y.2.1 y.2.2‖ ≤ C) (hm : ‖internal P r y.1‖ ≤ M) :
    ‖flow P r y‖ ≤ max V (max ((C+M)/S.inertia.c) C) := by
  have hh := (solve_bound S.inertia (applied S y.2.1 y.2.2 - internal P r y.1)).trans
    (div_le_div_of_nonneg_right ((norm_sub_le ..).trans (add_le_add hw hm)) S.inertia.pos.le)
  rw [flow_eq,Prod.norm_def,Prod.norm_def]
  rw [internal,← sub_sub] at hh
  exact max_le_max hv (max_le_max hh hz)

/-- Finite-time continuation follows from excluding collapse at a limit of
bounded potential energy. No compactness of Hilbert balls is assumed. -/
theorem extend_motion (hr : 0 < r) (hq : q ∈ Good S.L S.b.region) (v : H) (hT : 0 ≤ T)
    (closed : ∀ {f : ℝ → H} {a : H} {t E : ℝ}, Tendsto f (𝓝[<] t) (𝓝 a) →
      (∀ᶠ s in 𝓝[<] t, f s ∈ Good S.L S.b.region) →
      (∀ᶠ s in 𝓝[<] t, P.value (f s) ≤ E) → a ∈ Good S.L S.b.region) :
    ∃ x, Motion P r q v T x := by
  simp_rw [motion_iff]
  refine continue_path (x₀:=start q v) hT (open_valid S) (flow_lip P r) hq ?_
  intro b hb x hi hd
  have hx : ∀ s ∈ Ico 0 b, Motion P r q v s x := fun _ hs =>
    motion_iff.mpr ⟨hi,fun _ hu => hd _ ⟨hu.1,hu.2.trans_lt hs.2⟩⟩
  have hbnd := fun s (hs : s ∈ Ico 0 b) =>
    controls hr.le (hx _ hs) (right_mem_Icc.mpr hs.1) (hs.2.le.trans hb.2)
  have hq' (s) (hs : s ∈ Ico 0 b) :=
    ((hx _ hs).2 s (right_mem_Icc.mpr hs.1)).2.1
  obtain ⟨a,ha⟩ := deriv_limit (y:=fun s => (x s).1) (d:=fun s => (x s).2.1)
    hb.1 (fun s hs => ⟨hq' s hs,(hbnd s hs).1⟩)
  have hg := closed (E:=allowance P r q v T / r) ha
    ((eventually_mem_set.mpr (Ico_mem_nhdsLT hb.1)).mono fun s hs => (hd s hs).1)
    (by
      filter_upwards [Ico_mem_nhdsLT hb.1] with s hs
      exact (le_div_iff₀' hr).mpr (hbnd s hs).2.2)
  have hl : Tendsto (fun s => internal P r (x s).1) (𝓝[<] b) (𝓝 (internal P r a)) :=
    (internal_lip P r a hg).at_continuous.tendsto.comp ha
  have ht : ContinuousOn (fun s => internal P r (x s).1) (Ico 0 b) := by
    intro s hs
    exact ((internal_lip P r (x s).1 (hd s hs).1).at_continuous.comp
      (f:=fun t => (x t).1) (hq' s hs).continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := bounded_left hb.1 ht hl
  let V := velocityBound P r q v T
  obtain ⟨C,hC⟩ := ports_bounded S (max V (allowance P r q v T))
  have hf (s) (hs : s ∈ Ico 0 b) :
      ‖flow P r (x s)‖ ≤ max V (max ((C+M)/S.inertia.c) C) := by
    obtain ⟨hv,hh,_⟩ := hbnd s hs
    obtain ⟨hw,hz⟩ := hC _ _ (hv.trans (le_max_left ..)) (hh.trans (le_max_right ..))
    exact bounded_flow P r C M V hv hw hz (hM s hs)
  obtain ⟨z,hz⟩ := deriv_limit (y:=x) (d:=fun s => flow P r (x s))
    hb.1 (fun s hs => ⟨(hd s hs).2,hf s hs⟩)
  have he : z.1 = a := tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hz) ha
  exact ⟨z,show z.1 ∈ Good S.L S.b.region by rwa [he],hz⟩

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.controls
#print axioms Kasumi.FreeBoundary.Medium.Global.internal_lip
#print axioms Kasumi.FreeBoundary.Medium.Global.bounded_flow
#print axioms Kasumi.FreeBoundary.Medium.Global.extend_motion
