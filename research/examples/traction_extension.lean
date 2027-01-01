import traction_start
import free_labels

/-! Transfer data prescribed only on the material to a launch. The placement
is extended by subtracting its initial displacement. All velocity and
stress observations on the material are preserved on the closed interval,
including the endpoint derivatives of the tested momentum. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {b : Body} {m n : Motion} {c T ε t : ℝ}

/-- The gradient on a full closed region is independent of the chosen
smooth extension, including at labels on the boundary. -/
theorem spatial_on_body {f g : Vec → Vec} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (he : EqOn f g b.region) : EqOn (spatial f) (spatial g) b.region := by
  have hi : EqOn (fderiv ℝ f) (fderiv ℝ g) (interior b.region) := by
    intro x hx
    have hv : f =ᶠ[𝓝 x] g := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      exact he hy
    exact hv.fderiv_eq
  intro x hx
  have hd := hi.closure (hf.continuous_fderiv le_rfl) (hg.continuous_fderiv le_rfl) (b.full hx)
  funext i j
  unfold spatial
  rw [hd]

/-- An endpoint is sufficient for identifying a two-sided derivative once
both tested momentum functions are known to be differentiable there. -/
theorem momentum_transfer {a : ℝ → Vec → Vec}
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (hm : m.Momentum b c t)
    (ha : n.Accelerating b a t)
    (hp : ∀ s ∈ Icc 0 T, EqOn (n.pos s) (m.pos s) b.region)
    (hv : ∀ s ∈ Icc 0 T, EqOn (n.vel s) (m.vel s) b.region)
    (hF : ∀ᵐ x ∂b.vol, m.F t x = n.F t x) : n.Momentum b c t := by
  intro f hf
  obtain ⟨hi,hj,hd⟩ := hm f hf
  have hFs : ∀ᵐ x ∂b.shear, m.F t x = n.F t x := by
    rw [ae_iff,Body.shear,Measure.smul_apply]
    rw [nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_le_self _) (ae_iff.mp hF).le),
      smul_zero]
  have he : n.tension f t =ᵐ[b.shear] m.tension f t := by
    filter_upwards [b.shear_inside,hFs] with x hx hxF
    rw [Motion.tension,Motion.tension,hxF,hp t ht hx]
  have hg : n.traction b c f t =ᵐ[b.vol] m.traction b c f t := by
    filter_upwards [b.vol_inside,hF] with x hx hxF
    simp only [Motion.traction,Motion.compression,Motion.ambient,Motion.J,hxF,hp t ht hx]
  have hk : n.transport f t =ᵐ[b.mass] m.transport f t := by
    filter_upwards [b.mass_inside] with x hx
    rw [Motion.transport,Motion.transport,hv t ht hx,hp t ht hx]
  have hx (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ x, pair (n.vel s x) (f (n.pos s x)) ∂b.mass) =
        ∫ x, pair (m.vel s x) (f (m.pos s x)) ∂b.mass := by
    apply integral_congr_ae
    filter_upwards [b.mass_inside] with x hy
    rw [hv s hs hy,hp s hs hy]
  refine ⟨hi.congr he.symm,hj.congr hg.symm,?_⟩
  rw [integral_congr_ae he,integral_congr_ae hg,integral_congr_ae hk]
  have hu := uniqueDiffOn_Icc hT t ht
  have hn := Motion.probe_rate ha hf
  have hy := hd.hasDerivWithinAt.congr hx (hx t ht)
  exact hn.congr_deriv ((hn.hasDerivWithinAt.derivWithin hu).symm.trans (hy.derivWithin hu))

/-- Only the restriction of the placement to the body and some positive
initial interval needs to have a jointly twice continuously differentiable extension. -/
def SmoothStart (m : Motion) (b : Body) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∃ P : ℝ × Vec → Vec, ContDiff ℝ 2 P ∧
    ∀ s ∈ Icc 0 τ, ∀ x ∈ b.region, P (s,x) = m.pos s x

theorem launch_of_balance {u : Vec → Vec} (h : m.Balance b c T ε) (hT : 0 < T)
    (hc : SmoothStart m b)
    (hi : EqOn (m.pos 0) id b.region) (hu : ContDiff ℝ 1 u) (hv : EqOn (m.vel 0) u b.region) :
    ∃ L : ℝ, 0 < L ∧ ∃ n : Motion, Launch n b c L ∧
      ∀ p ∈ b.region, spatial (n.vel 0) p = spatial u p := by
  obtain ⟨τ,hτ,P,hP,hagree⟩ := hc
  let L := min T τ
  have hL : 0 < L := lt_min hT hτ
  have hT' {s : ℝ} (hs : s ∈ Icc 0 L) : s ∈ Icc 0 T :=
    ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  let X := fun z : ℝ × Vec => P z - P (0,z.2) + z.2
  let V := fun z : ℝ × Vec => fderiv ℝ X z (1,0)
  let n : Motion := ⟨fun t x => X (t,x),fun t x => V (t,x)⟩
  have hX : ContDiff ℝ 2 X :=
    (hP.sub (hP.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd))).add contDiff_snd
  have hV : ContDiff ℝ 1 V :=
    (hX.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hd (s : ℝ) (x : Vec) : HasDerivAt (fun t => n.pos t x) (n.vel s x) s :=
    (hX.differentiable (by norm_num) (s,x)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t,x)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  have hp (s : ℝ) (hs : s ∈ Icc 0 L) : EqOn (n.pos s) (m.pos s) b.region := by
    intro x hx
    change P (s,x) - P (0,x) + x = m.pos s x
    rw [hagree s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩ x hx,hagree 0 ⟨le_rfl,hτ.le⟩ x hx,
      hi hx,id_eq,sub_add_cancel]
  have hvel (s : ℝ) (hs : s ∈ Icc 0 L) : EqOn (n.vel s) (m.vel s) b.region := by
    intro x hx
    have he : EqOn (fun t => n.pos t x) (fun t => m.pos t x) (Icc 0 L) :=
      fun t ht => hp t ht hx
    have hm := ((h.regular s (hT' hs)).kinematic x hx).hasDerivWithinAt.congr he (he hs)
    have huq := uniqueDiffOn_Icc hL s hs
    exact ((hd s x).hasDerivWithinAt.derivWithin huq).symm.trans (hm.derivWithin huq)
  have ha (s : ℝ) : n.Accelerating b (fun t x => fderiv ℝ V (t,x) (1,0)) s := by
    refine ⟨hX.continuous,hV.continuous,(hV.continuous_fderiv le_rfl).clm_apply continuous_const,
      1,one_pos,fun x _ t _ => ⟨hd t x,?_⟩⟩
    exact (hV.differentiable le_rfl (t,x)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (s,x)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  refine ⟨L,hL,n,⟨hX,?_,hd,?_⟩,?_⟩
  · funext x
    simp [n,X]
  · intro s hs
    refine momentum_transfer hL hs (h.momentum s (hT' hs)) (ha s) hp hvel ?_
    apply Motion.match_gradient (h.regular s (hT' hs)) (hp s hs).symm
    exact (hX.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by norm_num)
  · have he := (hvel 0 ⟨le_rfl,hL.le⟩).trans hv
    exact fun _ hx => spatial_on_body
      (hV.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)) hu he hx

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.spatial_on_body
#print axioms Kasumi.FreeBoundary.Traction.momentum_transfer
#print axioms Kasumi.FreeBoundary.Traction.launch_of_balance
