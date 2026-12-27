import PulseSlab
import ShearLift

/-! A time-dependent three-dimensional shear wave with an arbitrary
transverse envelope. The common transported and relative steady gradients
have different transmission factors. -/
noncomputable section
namespace Kasumi.Wave3D
open Finset Set Slab MovingPatch
open SlipShock (A I)
open ShearLift (V frame extend ShearAt curl omega2)
open Amplify (Side planar)
open SlipLink (g)
open PhaseDrag (Law)
open StiffPhase (EOS)

section Lift

variable {ι : Type*} [Fintype ι] (G : ι → EOS) (f : Frame A Unit)
  (w v : ℝ → Patch ι A Unit) (d e : ℝ → ℝ → ℝ) (y : ℝ)

def lift : Patch ι V A :=
  { extend w 0 y with r := fun t x => (extend w (d t x) y).r t x }

theorem work_eq : work G (frame f) (lift w d y) = work G f (w y) := by
  funext t x
  exact congrFun (congrFun (ShearLift.work_eq G f w (d t x) y) t) x

theorem side_eq : sideFlow G (frame f) (lift w d y) = sideFlow G f (w y) := by
  funext t x
  exact congrFun (congrFun (ShearLift.side_eq G f w (d t x) y) t) x

theorem book_eq (a b l s r : ℝ) :
    book G (frame f) (lift w d y) (lift v e y) a b l s r =
    book G f (w y) (v y) a b l s r := by
  have hp : work G (frame f) (lift w d y) = work G (frame f) (extend w 0 y) :=
    (work_eq G f w d y).trans (ShearLift.work_eq G f w 0 y).symm
  have hp' : work G (frame f) (lift v e y) = work G (frame f) (extend v 0 y) :=
    (work_eq G f v e y).trans (ShearLift.work_eq G f v 0 y).symm
  have hs : sideFlow G (frame f) (lift w d y) = sideFlow G (frame f) (extend w 0 y) :=
    (side_eq G f w d y).trans (ShearLift.side_eq G f w 0 y).symm
  have hs' : sideFlow G (frame f) (lift v e y) = sideFlow G (frame f) (extend v 0 y) :=
    (side_eq G f v e y).trans (ShearLift.side_eq G f v 0 y).symm
  rw [←ShearLift.book_eq G f w v 0 y]
  simp only [book,hp,hp',hs,hs']
  rfl

variable {G f w v d e y} {a b l r s t x : ℝ}

theorem lift_solves (h : Solves G f (w y) t x) (hy : ShearAt G w (d t x) y t x) :
    Solves G (frame f) (lift w d y) t x := by
  have H := ShearLift.extend_solves h hy
  exact ⟨H.pde,H.dt,H.dx,H.side,H.dy⟩

theorem regular (h : Regular G f (w y) a b l r)
    (hy : ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, ShearAt G w (d t x) y t x) :
    Regular G (frame f) (lift w d y) a b l r := by
  refine ⟨h.time,h.space,fun t ht x hx => lift_solves (h.solves t ht x hx) (hy t ht x hx),
    h.storage,?_,?_,?_,?_,?_,?_⟩
  · exact (ShearLift.current_eq G f w 0 y).symm ▸ h.flux
  · have he : differential G (frame f) (lift w d y) none = differential G f (w y) none :=
      ShearLift.time_eq G f w 0 y
    rw [he]
    exact h.temporal
  · have he : differential G (frame f) (lift w d y) (some none) =
        differential G f (w y) (some none) := ShearLift.normal_eq G f w 0 y
    rw [he]
    exact h.normal
  · rw [work_eq]; exact h.pressure
  · have he : drag (lift w d y) = drag (w y) := ShearLift.drag_eq w 0 y
    rw [he]
    exact h.heating
  rw [side_eq]; exact h.side

theorem lift_across (h : Across G f (w y) (v y) a b l s r)
    (hl : ∀ t ∈ Icc a b, ∀ x ∈ Icc l s, ShearAt G w (d t x) y t x)
    (hr : ∀ t ∈ Icc a b, ∀ x ∈ Icc s r, ShearAt G v (e t x) y t x) :
    Across G (frame f) (lift w d y) (lift v e y) a b l s r := by
  refine ⟨regular h.left hl,regular h.right hr,fun t ht => ?_,?_,?_⟩
  · have hi := ShearLift.interface 0 (h.front t ht)
    exact ⟨hi.positive,hi.traces⟩
  · have he : reversible G (frame f) (lift w d y) (lift v e y) = reversible G f (w y) (v y) :=
      ShearLift.rev_eq G f w v 0 y
    rw [he]
    exact h.rev
  have he : heating G (frame f) (lift w d y) (lift v e y) = heating G f (w y) (v y) :=
    ShearLift.shock_eq G f w v 0 y
  rw [he]
  exact h.heat
end Lift

def family (r D z : ℝ) (C : ℝ → ℝ → ℝ) (h : I → I → ℝ) (y : ℝ) :=
  Pulse.pulse r D z (C y) h

def transverse (r z : ℝ) (C : ℝ → ℝ → ℝ) (y t x : ℝ) :=
  deriv (fun p => C p (t - Pulse.delay r z x)) y

def patch (r D z : ℝ) (C : ℝ → ℝ → ℝ) (h : I → I → ℝ) (y : ℝ) :=
  lift (family r D z C h) (transverse r z C y) y

variable {z y r x a b l : ℝ} (hz : 0 < z) (hb : z < 1)
  (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D : ℝ)
  {C : ℝ → ℝ → ℝ} (ht : Differentiable ℝ (C y))
  (hy : ∀ τ, DifferentiableAt ℝ (fun p => C p τ) y)
  {h : I → I → ℝ}

include hz hb hy

theorem transversal (hs : Side r x) (t : ℝ) (h : I → I → ℝ) :
    ShearAt (g L hL) (family r D z C h) (transverse r z C y t x) y t x :=
  ShearLift.transversal hz hb L hL D (hy (t - Pulse.delay r z x)).hasDerivAt hs t h

include ht

theorem solves (hs : Side r x) (t : ℝ) (hh : Law h) :
    Solves (g L hL) (frame (planar D)) (patch r D z C h y) t x :=
  lift_solves (Pulse.solves hz hb hs L hL D ht t hh) (transversal hz hb L hL D hy hs t h)

theorem vorticity (hs : Side r x) (t : ℝ) (h : I → I → ℝ) (i : I) :
    curl (patch r D z C h y) t x i =
      ![-transverse r z C y t x,0,-(SlipShock.s i * Real.sqrt 6) * Amplify.speed r z x -
        Pulse.rate r z (C y) t x / SlipShock.u r (Amplify.Z r z x)] := by
  have hu := transversal hz hb (fun _ => 0) (fun _ => le_rfl) D hy hs t h i
  have hv : deriv (fun a => ((patch r D z C h y).lateral t x 1 a i).v 1) 0 =
      transverse r z C y t x := (hu.vel_eq 1).deriv
  have hw : deriv (fun a => ((patch r D z C h y).lateral t x 1 a i).v 0) 0 = 0 :=
    (hu.vel_eq 0).deriv
  have h0 : deriv (fun a => ((patch r D z C h y).lateral t x 0 a i).v 2) 0 = 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv
  have h1 : deriv (fun a => ((patch r D z C h y).q t a i).v 2) x = 0 :=
    (hasDerivAt_const x (0:ℝ)).deriv
  rw [curl,hv,hw,h0,h1,zero_sub,sub_zero,←Pulse.spin hz hb hs D ht t h i]
  rfl

/-- Recover the volumetric dissipation on either smooth piece, including
the one-sided trace. This observation uses a velocity difference and a
difference of one curl component. Neither the incident wave nor its
temporal derivative needs to be known. -/
theorem local_drag (hs : Side r x) (t : ℝ) (h : I → I → ℝ) :
    let W := patch r D z C h y
    drag W t x = ((W.q t x 0).v 1 - (W.q t x 1).v 1) *
      (curl W t x 2 2 - curl W t x 0 2) := by
  have he : drag (patch r D z C h y) = drag (Pulse.pulse r D z (C y) h) :=
    ShearLift.drag_eq (family r D z C h) 0 y
  have hf : drag (Pulse.pulse r D z (C y) h) t x =
      12 * Amplify.Z r z x * Amplify.speed r z x :=
    Amplify.drag hz hb hs D (Pulse.wave r z (C y) t x) t h
  have hv (i : I) : ((patch r D z C h y).q t x i).v 1 =
      SlipShock.s i * Real.sqrt 6 * Amplify.Z r z x + Pulse.wave r z (C y) t x := by
    have hi := (SlipLink.unpack D (Pulse.wave r z (C y) t x) z (Amplify.coord r z x)
      (Amplify.sign hs) (Amplify.argument hz hb hs).1 (Amplify.argument hz hb hs).2 i).2.2
    rw [Amplify.reduce] at hi
    exact congrFun hi 1
  dsimp only
  rw [he,hf,hv,hv,vorticity hz hb D ht hy hs,vorticity hz hb D ht hy hs]
  have h₆ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  simp [SlipShock.s,SlipShock.final_coord]
  linear_combination -2 * Amplify.Z r z x * Amplify.speed r z x * h₆

def compression (z : ℝ) := (2+z)/(2-z)

omit ht hy in
theorem ordering : 1 < compression z ∧ compression z < Amplify.gain z := by
  have ht' : 0 < 2-z := by linarith only [hb]
  rw [compression,Amplify.gain]
  exact ⟨(one_lt_div ht').mpr (by linarith only [hz]),
    (div_lt_div_iff₀ ht' (sub_pos.mpr hb)).mpr (by nlinarith only [hz])⟩

/-- Separate the common and the slip part of the transverse curl by
observing phase 1, whose background slip vanishes. -/
theorem gain (t : ℝ) (h : I → I → ℝ) (i : I) :
    let U := patch 1 D z C h y
    let W := patch (-1) D z C h y
    curl W t 0 i 0 = curl U t 0 i 0 ∧
    curl W t 0 i 1 = 0 ∧ curl U t 0 i 1 = 0 ∧
    curl W t 0 1 2 = compression z * curl U t 0 1 2 ∧
    curl W t 0 i 2 - curl W t 0 1 2 =
      Amplify.gain z * (curl U t 0 i 2 - curl U t 0 1 2) := by
  have hp : 0 < 2 + z := by linarith only [hz]
  have hq : 0 < 2 - z := by linarith only [hb]
  dsimp only
  simp only [vorticity hz hb D ht hy (r:=1) (x:=0) (.inl ⟨rfl,le_rfl⟩),
    vorticity hz hb D ht hy (r:=-1) (x:=0) (.inr ⟨rfl,le_rfl⟩),
    transverse,Pulse.origin,Pulse.rate,Amplify.at_zero,Amplify.gain_speed hb]
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · simp [SlipShock.s,SlipShock.u,SlipShock.final_coord,compression,←sub_eq_add_neg]
    field_simp
    ring
  simp [SlipShock.final_coord]
  ring

def spinSum (W : Patch I V A) (t x : ℝ) := ∑ i, omega2 W t x i

theorem spin_formula (hs : Side r 0) (t : ℝ) (h : I → I → ℝ) :
    let W := patch r D z C h y
    spinSum W t 0 =
      3 * (deriv (fun p => C p t) y)^2 + 12 * Amplify.speed r z 0 ^ 2 +
      3 * (curl W t 0 1 2)^2 := by
  dsimp only
  simp only [spinSum,omega2,Fin.sum_univ_three,vorticity hz hb D ht hy hs]
  simp [SlipShock.final_coord,transverse,Pulse.origin,SlipShock.s]
  linear_combination 2 * Amplify.speed r z 0 ^ 2 *
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)

theorem strict (t : ℝ) (h : I → I → ℝ) :
    let U := patch 1 D z C h y
    let W := patch (-1) D z C h y
    spinSum U t 0 < spinSum W t 0 ∧
    drag W t 0 = Amplify.gain z * drag U t 0 := by
  dsimp only
  constructor
  · have hc := (gain hz hb D ht hy t h 1).2.2.2.1
    have hp := Amplify.velocity_scale hz hb (r:=1) (x:=0) (.inl ⟨rfl,le_rfl⟩)
    have hs := pow_lt_pow_left₀ (show Amplify.speed 1 z 0 < Amplify.gain z *
        Amplify.speed 1 z 0 from lt_mul_of_one_lt_left hp (Amplify.gain_gt hz hb)) hp.le
        (by norm_num : 2 ≠ 0)
    have hq := pow_lt_pow_left₀ (ordering hz hb).1 zero_le_one (by norm_num : 2 ≠ 0)
    have hr := mul_le_mul_of_nonneg_right hq.le
      (sq_nonneg (curl (patch 1 D z C h y) t 0 1 2))
    rw [spin_formula hz hb D ht hy (.inl ⟨rfl,le_rfl⟩),
      spin_formula hz hb D ht hy (.inr ⟨rfl,le_rfl⟩),hc,Amplify.gain_speed hb,
      mul_pow (compression z)]
    linarith only [hs,hr]
  have he (r : ℝ) : drag (patch r D z C h y) = drag (Pulse.pulse r D z (C y) h) :=
    ShearLift.drag_eq (family r D z C h) 0 y
  rw [he,he]
  have hp (r : ℝ) : drag (Pulse.pulse r D z (C y) h) t 0 =
      drag (Amplify.patch r D (C y t) z h) t 0 := by
    simp only [drag,Pulse.pulse,Pulse.wave,Pulse.origin,sub_zero,Amplify.patch]
  rw [hp,hp,Amplify.gain_total hz hb]

/-- The two one-sided differences of transverse curl determine the
pressure jump parameter, even when the incidence is unknown. -/
def contrast (W : Patch I V A) (t x : ℝ) :=
  curl W t x 2 2 - curl W t x 0 2

def strength (U W : Patch I V A) (t : ℝ) :=
  (contrast W t 0 - contrast U t 0) / (contrast W t 0 + contrast U t 0)

theorem contrast_eq (hs : Side r x) (t : ℝ) (h : I → I → ℝ) :
    contrast (patch r D z C h y) t x = 2 * Real.sqrt 6 * Amplify.speed r z x := by
  rw [contrast,vorticity hz hb D ht hy hs,vorticity hz hb D ht hy hs]
  simp [SlipShock.s,SlipShock.final_coord]
  ring

theorem recover (t : ℝ) (h : I → I → ℝ) :
    let U := patch 1 D z C h y
    let W := patch (-1) D z C h y
    0 < contrast U t 0 ∧ contrast U t 0 < contrast W t 0 ∧ strength U W t = z := by
  dsimp only
  rw [strength,contrast_eq hz hb D ht hy (.inl ⟨rfl,le_rfl⟩),
    contrast_eq hz hb D ht hy (.inr ⟨rfl,le_rfl⟩)]
  have hq : 0 < 2 * Real.sqrt 6 := by positivity
  have hp := mul_pos hq (Amplify.velocity_scale hz hb (r:=1) (x:=0) (.inl ⟨rfl,le_rfl⟩))
  have hs : 2 * Real.sqrt 6 * Amplify.speed 1 z 0 <
      2 * Real.sqrt 6 * Amplify.speed (-1) z 0 := by
    rw [Amplify.gain_speed hb,mul_left_comm]
    exact lt_mul_of_one_lt_left hp (Amplify.gain_gt hz hb)
  refine ⟨hp,hs,(div_eq_iff (add_pos (hp.trans hs) hp).ne').mpr ?_⟩
  rw [Amplify.speed,Amplify.speed,Amplify.at_zero,Amplify.at_zero]
  ring

omit ht hy in
theorem front (y t : ℝ) (C : ℝ → ℝ → ℝ) (h : I → I → ℝ) :
    Interface (g L hL) (frame (planar D))
      (patch 1 D z C h y) (patch (-1) D z C h y) t 0 := by
  have hi := ShearLift.interface (w:=family 1 D z C h) (v:=family (-1) D z C h)
    (y:=y) 0 (PulseSlab.front hz hb L hL D (C y) h t)
  exact ⟨hi.positive,hi.traces⟩

theorem across (hh : Law h) (ha : a ≤ b) (hl : l ≤ 0) (hr : 0 ≤ r) :
    Across (g L hL) (frame (planar D))
      (patch 1 D z C h y) (patch (-1) D z C h y) a b l 0 r :=
  lift_across (PulseSlab.across hz hb L hL D ht hh ha hl hr)
    (fun t _ _ hx => transversal hz hb L hL D hy (.inl ⟨rfl,hx.2⟩) t h)
    (fun t _ _ hx => transversal hz hb L hL D hy (.inr ⟨rfl,hx.1⟩) t h)

theorem shock_from_curl (h : I → I → ℝ) (t : ℝ) :
    let U := patch 1 D z C h y
    let W := patch (-1) D z C h y
    heating (g L hL) (frame (planar D)) U W 0 t =
      8 * (strength U W t)^3 / (2-strength U W t) := by
  dsimp only
  have he : heating (g L hL) (frame (planar D)) (patch 1 D z C h y) (patch (-1) D z C h y) =
      heating (g L hL) (planar D) (family 1 D z C h y) (family (-1) D z C h y) :=
    ShearLift.shock_eq (g L hL) (planar D) (family 1 D z C h) (family (-1) D z C h) 0 y
  rw [he,(recover hz hb D ht hy t h).2.2]
  exact PulseSlab.shock hz hb L hL D (C y) h t

def observedShock (U W : Patch I V A) (t : ℝ) :=
  8 * strength U W t ^ 3 / (2-strength U W t)

def observedDrag (W : Patch I V A) (t x : ℝ) :=
  ((W.q t x 0).v 1 - (W.q t x 1).v 1) * contrast W t x

theorem integrate_drag {u v : ℝ} (hu : u ≤ v) (hi : ∀ x ∈ Icc u v, Side r x)
    (h : I → I → ℝ) (a b : ℝ) :
    let W := patch r D z C h y
    quad a b u v (drag W) = quad a b u v (observedDrag W) := by
  apply intervalIntegral.integral_congr
  intro t _
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu]
  intro x hx
  exact local_drag hz hb D ht hy (hi x hx) t h

theorem observed_budget {Cells Faces : Type*} [Fintype Cells] [Fintype Faces]
    {S : CompareFV.Scheme Cells Faces I V}
    {q : ℝ → FaceHeat.State Cells I V} {τ : ℕ → ℝ}
    {v w : ℕ → FaceHeat.State Cells I V} {N : ℕ}
    (hh : Law h) (ha : a ≤ b) (hl : l ≤ 0) (hr : 0 ≤ r)
    (hn : CompareFV.Trial (g L hL) S q τ v w N a b) :
    let U := patch 1 D z C h y
    let W := patch (-1) D z C h y
    let B := book (g L hL) (frame (planar D)) U W a b l 0 r
    let e := FiveTerms.parts S q τ v w N a b B
    FaceHeat.internal (w N) - FaceHeat.internal (q a) + B.outflow - B.reversible =
      (∫ t in a..b, observedShock U W t) +
      (quad a b l 0 (observedDrag U) + quad a b 0 r (observedDrag W)) +
      e.space + e.time + e.iteration := by
  intro U W B e
  have hc := across hz hb L hL D ht hy hh ha hl hr
  have hs : e.shock = (∫ t in a..b, observedShock U W t) :=
    intervalIntegral.integral_congr fun t _ => shock_from_curl hz hb L hL D ht hy h t
  have hd : e.friction = quad a b l 0 (observedDrag U) + quad a b 0 r (observedDrag W) :=
    congrArg₂ (·+·) (integrate_drag hz hb D ht hy (r:=1) hl
        (fun _ hp => .inl ⟨rfl,hp.2⟩) h a b)
      (integrate_drag hz hb D ht hy (r:=-1) hr (fun _ hp => .inr ⟨rfl,hp.1⟩) h a b)
  rw [←hs,←hd]
  exact (FiveTerms.pde hc hn).1

omit hz hb ht hy
theorem all_mach (hh : Law h) {N M : ℝ} (hN : 1 < N) (hM : 0 ≤ M) (i : I)
    (y₀ t₀ : ℝ) (p : ℝ → ℝ → ℝ) (hp : ∀ y, Differentiable ℝ (p y))
    (hp' : ∀ t, Differentiable ℝ (fun y => p y t)) :
    ∃ z D c : ℝ, let C := fun y t => p y t - p y₀ t₀ + c;
      0 < z ∧ z < 1 ∧ Amplify.gain z = (4*N^2-1)/3 ∧
      FrontHeat.mach (g L hL i) ((patch 1 D z C h y₀).q t₀ 0 i) = M ∧
      ∀ y, let U := patch 1 D z C h y
           let W := patch (-1) D z C h y
           (∀ t, (∀ k, let Q := U.q t 0 k
                       Q.ρ*(NormalTrace.u ((frame (planar D)).ν t) Q - D)^2 /
                         ((g L hL k).γ*Q.p) = N^2) ∧
             spinSum U t 0 < spinSum W t 0 ∧
             heating (g L hL) (frame (planar D)) U W 0 t = observedShock U W t) ∧
           ∀ a b l r : ℝ, a ≤ b → l ≤ 0 → 0 ≤ r →
             Across (g L hL) (frame (planar D)) U W a b l 0 r := by
  obtain ⟨z,D,c,hz,hb,hn,hm⟩ := SlipShock.prescribe hN hM i
  let C := fun y t => p y t - p y₀ t₀ + c
  have ha : 0 < z-0 := by simpa
  have he : z-0 < 1 := by simpa
  have qeq (y t : ℝ) (k : I) : (patch 1 D z C h y).q t 0 k =
      ShearLift.state (SlipLink.q 1 D (C y t) z 0 k) := by
    simp only [patch,lift,extend,family,Pulse.pulse,Amplify.field,Amplify.base,Pulse.wave,
      Pulse.origin,sub_zero]
  refine ⟨z,D,c,?_⟩
  dsimp only
  refine ⟨hz,hb,Amplify.gain_mach hz hb (hn 0),?_,?_⟩
  · change FrontHeat.mach (g L hL i) ((patch 1 D z C h y₀).q t₀ 0 i) = M
    rw [qeq,ShearLift.mach_eq,show C y₀ t₀ = c by simp [C]]
    simpa only [sub_zero,hm] using SlipLink.mach L hL D c z 0 (r:=1) (.inl rfl) ha he i
  intro y
  have ht : Differentiable ℝ (C y) := fun t =>
    (((hp y t).sub_const (p y₀ t₀))).add_const c
  have hy : ∀ τ, DifferentiableAt ℝ (fun u => C u τ) y :=
    fun t => ((hp' t y).sub_const (p y₀ t₀)).add_const c
  refine ⟨fun t => ⟨?_,(strict hz hb D ht hy t h).1,
    shock_from_curl hz hb L hL D ht hy h t⟩,
    fun _ _ _ _ ht' hl hr => across hz hb L hL D ht hy hh ht' hl hr⟩
  intro k
  simp only [C] at qeq
  simp only [qeq,frame,ShearLift.u_eq]
  simpa only [sub_zero,hn,planar,ShearLift.state] using
    SlipLink.normalMach L hL D (C y t) z 0 (r:=1) (.inl rfl) ha he k
end Kasumi.Wave3D
#print axioms Kasumi.Wave3D.work_eq
#print axioms Kasumi.Wave3D.side_eq
#print axioms Kasumi.Wave3D.book_eq
#print axioms Kasumi.Wave3D.lift_solves
#print axioms Kasumi.Wave3D.regular
#print axioms Kasumi.Wave3D.lift_across
#print axioms Kasumi.Wave3D.transversal
#print axioms Kasumi.Wave3D.solves
#print axioms Kasumi.Wave3D.vorticity
#print axioms Kasumi.Wave3D.local_drag
#print axioms Kasumi.Wave3D.ordering
#print axioms Kasumi.Wave3D.gain
#print axioms Kasumi.Wave3D.spin_formula
#print axioms Kasumi.Wave3D.strict
#print axioms Kasumi.Wave3D.contrast_eq
#print axioms Kasumi.Wave3D.recover
#print axioms Kasumi.Wave3D.front
#print axioms Kasumi.Wave3D.across
#print axioms Kasumi.Wave3D.shock_from_curl
#print axioms Kasumi.Wave3D.integrate_drag
#print axioms Kasumi.Wave3D.observed_budget
#print axioms Kasumi.Wave3D.all_mach
