import medium_wave_face

/-! A single four-variable test in the shock chart ((y,z),(t,x-Dt)).
Integration is with respect to product Lebesgue measure on a box. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Wave
open Reaction Material MeasureTheory Set
open NormalTrace (j u localState)

abbrev Plane := ℝ × ℝ
abbrev SpaceTime := Plane × Plane
abbrev Test := SpaceTime → ℝ

structure Window where
  a : ℝ
  b : ℝ
  l : ℝ
  r : ℝ
  ab : a ≤ b
  lr : l ≤ r

def area (W : Window) :=
  (volume.restrict (Ioc W.a W.b)).prod (volume.restrict (Ioc W.l W.r))

instance (W : Window) : SFinite (area W) := by
  unfold area
  infer_instance

theorem area_eq (W : Window) {P : Profile} (hp : Continuous P) :
    (∫ p, P p ∂area W) = pairing W.a W.b W.l W.r P := by
  rw [area,integral_prod P (box_integrable hp W.a W.b W.l W.r)]
  simp only [pairing,intervalIntegral.integral_of_le W.ab,intervalIntegral.integral_of_le W.lr]

theorem box_four (Y T : Window) {g : Test} (h : Continuous g) :
    Integrable g ((area Y).prod (area T)) := by
  simp only [area,Measure.prod_restrict]
  exact (h.continuousOn.integrableOn_compact
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

def tangential (ψ : Test) (v : Plane) (p : SpaceTime) :=
  fderiv ℝ (fun q => ψ (q,p.2)) p.1 v

def longitudinal (ψ : Test) (v : Plane) (p : SpaceTime) :=
  fderiv ℝ (fun q => ψ (p.1,q)) p.2 v

variable {ψ : Test}

theorem test_continuous (h : ContDiff ℝ 1 ψ) (v : Plane) :
    Continuous (tangential ψ v) ∧ Continuous (longitudinal ψ v) := by
  have hd := h.continuous_fderiv le_rfl
  constructor
  · suffices tangential ψ v = (fun p => fderiv ℝ ψ p (v,0)) by
      rw [this]
      exact hd.clm_apply continuous_const
    funext p
    have hc := (h.differentiable le_rfl p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜:=ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1 (𝕜:=ℝ)))
    unfold tangential
    exact congrArg (fun u : Plane →L[ℝ] ℝ => u v) hc.fderiv
  · suffices longitudinal ψ v = (fun p => fderiv ℝ ψ p (0,v)) by
      rw [this]
      exact hd.clm_apply continuous_const
    funext p
    have hc := (h.differentiable le_rfl p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2 (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) p.2))
    unfold longitudinal
    exact congrArg (fun u : Plane →L[ℝ] ℝ => u v) hc.fderiv

def stateAt (D : ℝ) (w : Field) (p : SpaceTime) := chartValue D p.1.1 p.1.2 w p.2

def normalPart (D : ℝ) (w : Field) (k : Law) (ψ : Test) (p : SpaceTime) :=
  amount k (stateAt D w p) * longitudinal ψ (1,0) p +
    movingFlux k D (stateAt D w p) * longitudinal ψ (0,1) p

def sidePart (D : ℝ) (w : Field) (k : Law) (ψ : Test) (p : SpaceTime) :=
  flux k 1 (stateAt D w p) * tangential ψ (1,0) p +
    flux k 2 (stateAt D w p) * tangential ψ (0,1) p

def testIntegral (Y T : Window) (D : ℝ) (w : Field) (k : Law) (ψ : Test) :=
  ∫ p, normalPart D w k ψ p + sidePart D w k ψ p ∂(area Y).prod (area T)

variable (a : Gas) (k : Law) {F : Profile}

theorem y_smooth : ContDiff ℝ 1 (fun b => flux k 1 (swirl a b)) := by
  have hp : ContDiff ℝ 1 (fun b => pressureTerm k 1 (swirl a b)) := by
    cases k with
    | momentum i =>
      exact contDiff_const (c:=if i = 1 then FrontHeat.p pistonGas a else 0)
    | energy => exact (contDiff_const (c:=FrontHeat.p pistonGas a)).mul contDiff_id
    | _ => exact contDiff_const
  exact (contDiff_id.mul (value_smooth a k)).add hp

theorem full_continuity (D m : ℝ) (hF : ContDiff ℝ 1 F) (h : ContDiff ℝ 1 ψ) :
    Continuous (normalPart D (flow D m a F) k ψ) ∧
    Continuous (sidePart D (flow D m a F) k ψ) := by
  let f : SpaceTime → ℝ := fun p =>
    F (phase D m a.ρ p.2.1 (p.2.2 + D*p.2.1),p.1.2)
  have hf : Continuous f := by
    have ht : Continuous (fun p : SpaceTime => p.2.1) := continuous_snd.fst
    have hx : Continuous (fun p : SpaceTime => p.2.2) := continuous_snd.snd
    exact hF.continuous.comp ((continuous_const.mul
      ((hx.add (continuous_const.mul ht)).sub (continuous_const.mul ht)) |>.sub
      (continuous_const.mul ht)).prodMk continuous_fst.snd)
  have hp := (value_smooth a k).continuous.comp hf
  have hq : Continuous (fun p => movingFlux k D (swirl a (f p))) := by
    simp only [movingFlux,flux,stress_x]
    exact ((continuous_const.mul hp).add continuous_const).sub (continuous_const.mul hp)
  have hr := (y_smooth a k).continuous.comp hf
  have hs : Continuous (fun p => flux k 2 (swirl a (f p))) := by
    simp only [flux_z]
    exact continuous_const
  obtain ⟨hy,ht⟩ := test_continuous h (1,0)
  obtain ⟨hz,hx⟩ := test_continuous h (0,1)
  exact ⟨(hp.mul ht).add (hq.mul hx),(hr.mul hy).add (hs.mul hz)⟩

def SideZero (Y : Window) (ψ : Test) : Prop :=
  ∀ p, (∀ z ∈ Icc Y.l Y.r, ψ ((Y.a,z),p) = 0 ∧ ψ ((Y.b,z),p) = 0) ∧
    (∀ y ∈ Icc Y.a Y.b, ψ ((y,Y.l),p) = 0 ∧ ψ ((y,Y.r),p) = 0)

theorem side_zero (D m : ℝ) (hF : ContDiff ℝ 1 F) (h : ContDiff ℝ 1 ψ)
    (Y : Window) (hs : SideZero Y ψ) (p : Plane) :
    (∫ q, sidePart D (flow D m a F) k ψ (q,p) ∂area Y) = 0 := by
  let ξ := phase D m a.ρ p.1 (p.2 + D*p.1)
  let P : Profile := fun q => flux k 1 (swirl a (F (ξ,q.2)))
  let Q : Profile := fun _ => pressureTerm k 2 (swirl a 0)
  let φ : Profile := fun q => ψ (q,p)
  have hp : ContDiff ℝ 1 P := (y_smooth a k).comp (hF.comp (contDiff_const.prodMk contDiff_snd))
  have hq : ContDiff ℝ 1 Q := contDiff_const
  have hφ : ContDiff ℝ 1 φ := h.comp (contDiff_id.prodMk contDiff_const)
  have hdiv (y z : ℝ) : dt P (y,z) + ds Q (y,z) = 0 := by
    rw [(time_partial hp y z).unique (hasDerivAt_const y (P (y,z))),
      (space_partial hq y z).unique (hasDerivAt_const z (Q (y,z))),add_zero]
  have he : (fun q => sidePart D (flow D m a F) k ψ (q,p)) = P * dt φ + Q * ds φ := by
    funext q
    simp only [sidePart,stateAt,chartValue,flow,flux_z]
    rfl
  have hc : Continuous (fun q => sidePart D (flow D m a F) k ψ (q,p)) :=
    (full_continuity a k D m hF h).2.comp (continuous_id.prodMk continuous_const)
  rw [area_eq Y hc,he,by_parts Y.ab Y.lr hp hq hdiv hφ (fun z hz => ((hs p).1 z hz).1)
      (fun z hz => ((hs p).1 z hz).2)]
  refine Eq.trans ?_ (show (∫ _y in Y.a..Y.b, (0:ℝ)) = 0 by simp)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le Y.ab]
  intro y hy
  simp only [φ,((hs p).2 y hy).1,((hs p).2 y hy).2,mul_zero,sub_zero]

theorem integrate_slices (D m : ℝ) (hF : ContDiff ℝ 1 F) (h : ContDiff ℝ 1 ψ)
    (Y T : Window) (hs : SideZero Y ψ) :
    let w := flow D m a F
    testIntegral Y T D w k ψ =
      ∫ q, against D q.1 q.2 T.a T.b T.l T.r w k (fun p => ψ (q,p)) ∂area Y := by
  obtain ⟨hn,ht⟩ := full_continuity a k D m hF h
  let w := flow D m a F
  have hi := box_four Y T hn
  have hj := box_four Y T ht
  have hz : (∫ p, sidePart D w k ψ p ∂(area Y).prod (area T)) = 0 := by
    rw [integral_prod _ hj,integral_integral_swap
      (f:=fun q p => sidePart D w k ψ (q,p)) hj]
    simp only [w,side_zero a k D m hF h Y hs,integral_zero]
  dsimp only
  rw [testIntegral,integral_add hi hj,hz,add_zero,integral_prod _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  have hc : Continuous (fun p => normalPart D w k ψ (q,p)) :=
    hn.comp (continuous_const.prodMk continuous_id)
  exact area_eq T hc

theorem slice_integrable (D m : ℝ) (hF : ContDiff ℝ 1 F) (h : ContDiff ℝ 1 ψ)
    (Y T : Window) :
    Integrable (fun q => against D q.1 q.2 T.a T.b T.l T.r (flow D m a F) k
      (fun p => ψ (q,p))) (area Y) := by
  have hn := (full_continuity a k D m hF h).1
  refine (box_four Y T hn).integral_prod_left.congr (ae_of_all _ fun q => ?_)
  have hc : Continuous (fun p => normalPart D (flow D m a F) k ψ (q,p)) :=
    hn.comp (continuous_const.prodMk continuous_id)
  exact area_eq T hc

def OuterZero (T : Window) (ψ : Test) : Prop :=
  ∀ q, (∀ s ∈ Icc T.l T.r, ψ (q,T.a,s) = 0 ∧ ψ (q,T.b,s) = 0) ∧
    (∀ t ∈ Icc T.a T.b, ψ (q,t,T.l) = 0 ∧ ψ (q,t,T.r) = 0)

def facing (T : Window) (σ : ℝ → ℝ → ℝ → ℝ) (ψ : Test) (q : Plane) :=
  ∫ t in T.a..T.b, -(σ t q.1 q.2) * ψ (q,t,0)

/-- The two open sides are integrated separately. Their shared plane
has zero bulk measure and contributes through the right hand side. -/
def WeakVolume (D : ℝ) (L R : Field) (k : Law) (σ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (Y T : Window) (hl : T.l ≤ 0) (hr : 0 ≤ T.r), ∀ ψ : Test,
    ContDiff ℝ 1 ψ → SideZero Y ψ → OuterZero T ψ →
    Integrable (facing T σ ψ) (area Y) ∧
    testIntegral Y ⟨T.a,T.b,T.l,0,T.ab,hl⟩ D L k ψ +
      testIntegral Y ⟨T.a,T.b,0,T.r,T.ab,hr⟩ D R k ψ = ∫ q, facing T σ ψ q ∂area Y

theorem spacetime_balance (U : ℝ) {r : ℝ} (hr : 0 < r) (hF : ContDiff ℝ 1 F) :
    let L := incidentField U r F
    let R := transmittedField U r hr F
    WeakVolume (U-mach r) L R k (source k (U-mach r) L R) := by
  intro L R Y T hl hx φ hφ hs ht
  let T₁ : Window := ⟨T.a,T.b,T.l,0,T.ab,hl⟩
  let T₂ : Window := ⟨T.a,T.b,0,T.r,T.ab,hx⟩
  have h₁ := slice_integrable (upstream U 0 0) k (U-mach r) (mach r) hF hφ Y T₁
  have h₂ := slice_integrable (downstream U 0 0 r hr.le) k (U-mach r) (mach r) hF hφ Y T₂
  have he (q : Plane) := weak_balance U hr hF k q.1 q.2 T.a T.b T.l T.r T.ab hl hx
    (fun p => φ (q,p)) (hφ.comp (contDiff_const.prodMk contDiff_id)) (ht q).1 (ht q).2
  refine ⟨(h₁.add h₂).congr (ae_of_all _ he),?_⟩
  unfold L R incidentField transmittedField
  rw [integrate_slices _ k _ _ hF hφ Y T₁ hs,integrate_slices _ k _ _ hF hφ Y T₂ hs,
    ← integral_add h₁ h₂]
  exact integral_congr_ae (ae_of_all _ he)

theorem entropy_inequality (U : ℝ) {r : ℝ} (hr : 0 < r) (hF : ContDiff ℝ 1 F)
    (Y T : Window) (hl : T.l ≤ 0) (hx : 0 ≤ T.r)
    (h : ContDiff ℝ 1 ψ) (hs : SideZero Y ψ) (ht : OuterZero T ψ)
    (hn : ∀ p, 0 ≤ ψ p) :
    testIntegral Y ⟨T.a,T.b,T.l,0,T.ab,hl⟩ (U-mach r) (incidentField U r F) .entropy ψ +
      testIntegral Y ⟨T.a,T.b,0,T.r,T.ab,hx⟩ (U-mach r) (transmittedField U r hr F) .entropy ψ ≤
        0 := by
  rw [(spacetime_balance .entropy U hr hF Y T hl hx ψ h hs ht).2]
  apply integral_nonpos_of_ae
  refine ae_of_all _ fun q => ?_
  unfold facing
  rw [intervalIntegral.integral_of_le T.ab]
  apply integral_nonpos_of_ae
  refine ae_of_all _ fun t => ?_
  have hp := (face_balance U hr F t q.1 q.2).2.2.2.2.2.2.2.2
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (hn _)

end Kasumi.FreeBoundary.Medium.Wave
end
#print axioms Kasumi.FreeBoundary.Medium.Wave.area_eq
#print axioms Kasumi.FreeBoundary.Medium.Wave.box_four
#print axioms Kasumi.FreeBoundary.Medium.Wave.test_continuous
#print axioms Kasumi.FreeBoundary.Medium.Wave.y_smooth
#print axioms Kasumi.FreeBoundary.Medium.Wave.full_continuity
#print axioms Kasumi.FreeBoundary.Medium.Wave.side_zero
#print axioms Kasumi.FreeBoundary.Medium.Wave.integrate_slices
#print axioms Kasumi.FreeBoundary.Medium.Wave.slice_integrable
#print axioms Kasumi.FreeBoundary.Medium.Wave.spacetime_balance
#print axioms Kasumi.FreeBoundary.Medium.Wave.entropy_inequality
