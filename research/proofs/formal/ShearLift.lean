import MovingPatch
import Amplify
import AmplifySlab

/-! Lift a family of planar patches into three velocity components.
The coordinates are the moving normal x, the tangent and a second
tangent y. Velocity has zero y component. The y flux of y momentum
is still the full physical pressure. Its derivative must vanish. -/
noncomputable section
namespace Kasumi.ShearLift
open EulerRay MovingPatch PhaseDrag Finset
open StiffPhase (EOS)
open NormalTrace (State)
open SlipShock (A I)
attribute [local simp] SlipShock.final_coord

abbrev V := Fin 3

def vec (v : A → ℝ) : V → ℝ := ![v 0,v 1,0]
def state (q : State A) : State V := ⟨q.ρ,q.p,vec q.v,q.density,q.pressure⟩
def axis (n : Axis A) : Axis V := ⟨vec n.ν,n.D⟩
def rate3 (r : Rates A) : Rates V := ⟨r.dm,vec r.dp,r.dE,vec r.dv⟩
def yAxis : Axis V := ⟨![0,0,1],0⟩
def shear (d : ℝ) : Rates V := ⟨0,0,0,![0,d,0]⟩
def frame (f : Frame A Unit) : Frame V A :=
  ⟨fun t => vec (f.ν t),f.D,f.scale,![axis (f.tangent ()),yAxis]⟩

theorem normal_axis (f : Frame A Unit) (t : ℝ) :
    normal (frame f) t = axis (normal f t) := by
  simp [normal,frame,axis,vec]
  funext j
  fin_cases j <;> simp

theorem time_axis : axis (time A) = time V := by
  simp [time,axis,vec]

theorem along {e : EOS} {n : Axis A} {q : ℝ → State A} {t : ℝ} {r : Rates A}
    (h : Along e n q t r) :
    Along e (axis n) (fun s => state (q s)) t (rate3 r) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [axis,state,vec,mass,NormalTrace.j,NormalTrace.u,rate3,
      Fin.sum_univ_two,Fin.sum_univ_three] using h.mass_eq
  · intro j
    fin_cases j
    · simpa [axis,state,vec,mom,mass,NormalTrace.j,NormalTrace.u,rate3,FrontHeat.p,
        Fin.sum_univ_two,Fin.sum_univ_three] using h.mom_eq 0
    · simpa [axis,state,vec,mom,mass,NormalTrace.j,NormalTrace.u,rate3,FrontHeat.p,
        Fin.sum_univ_two,Fin.sum_univ_three] using h.mom_eq 1
    simpa [axis,state,vec,mom,rate3] using hasDerivAt_const t (0:ℝ)
  · simpa [axis,state,vec,total,NormalTrace.u,rate3,FrontHeat.p,FrontHeat.E,FrontHeat.U,
      Fin.sum_univ_two,Fin.sum_univ_three] using h.energy_eq
  intro j
  fin_cases j
  · exact h.vel_eq 0
  · exact h.vel_eq 1
  exact hasDerivAt_const _ _

theorem admissible {e : EOS} {ν : A → ℝ} {D : ℝ} {a b : State A}
    (h : FrontHeat.Admissible e ν D a b) :
    FrontHeat.Admissible e (vec ν) D (state a) (state b) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · simpa [state,vec,NormalTrace.j,NormalTrace.u,Fin.sum_univ_two,Fin.sum_univ_three]
      using h.1.mass
  · intro i
    fin_cases i
    · simpa [state,vec,NormalTrace.j,NormalTrace.u,FrontHeat.p,Fin.sum_univ_two,Fin.sum_univ_three]
        using h.1.momentum 0
    · simpa [state,vec,NormalTrace.j,NormalTrace.u,FrontHeat.p,Fin.sum_univ_two,Fin.sum_univ_three]
        using h.1.momentum 1
    simp [state,vec]
  · simpa [state,vec,NormalTrace.u,FrontHeat.p,FrontHeat.E,FrontHeat.U,
      Fin.sum_univ_two,Fin.sum_univ_three] using h.1.energyFlux
  · simpa [vec,Fin.sum_univ_two,Fin.sum_univ_three] using h.2.1
  simpa [state,vec,NormalTrace.j,NormalTrace.u,Fin.sum_univ_two,Fin.sum_univ_three]
    using h.2.2

theorem neg_vec (ν : A → ℝ) : -(vec ν) = vec (-ν) := by
  funext i
  fin_cases i <;> simp [vec]

variable {ι : Type*} [Fintype ι]

def extend (w : ℝ → Patch ι A Unit) (d y : ℝ) : Patch ι V A where
  q := fun t x i => state ((w y).q t x i)
  k := (w y).k
  h := (w y).h
  r := fun t x s i => match s with
    | none => rate3 ((w y).r t x none i)
    | some none => rate3 ((w y).r t x (some none) i)
    | some (some j) =>
      if j = 0 then rate3 ((w y).r t x (some (some ())) i) else shear d
  lateral := fun t x j a i =>
    if j = 0 then state ((w y).lateral t x () a i) else state ((w (y+a)).q t x i)

variable {G : ι → EOS} {f : Frame A Unit} {w v : ℝ → Patch ι A Unit}
  {d y t x : ℝ}

omit [Fintype ι] in
theorem interface (d : ℝ) (h : Interface G f (w y) (v y) t x) :
    Interface G (frame f) (extend w d y) (extend v d y) t x := by
  refine ⟨h.positive,fun i => ?_⟩
  rcases h.traces i with hp|hp
  · exact Or.inl (admissible hp)
  right
  simp only [frame,extend,neg_vec]
  exact admissible hp

theorem equations (d : ℝ) (h : Solves G f (w y) t x) :
    At G (slot (frame f) t) ((extend w d y).q t x) ((extend w d y).k t x)
      ((extend w d y).h t x) ((extend w d y).r t x) := by
  refine ⟨h.pde.drag,h.pde.exchange,fun i => ?_,fun i j => ?_,fun i => ?_⟩
  · simpa [extend,rate3,shear,Fintype.sum_option,Fin.sum_univ_two,Fintype.sum_unique]
      using h.pde.mass_eq i
  · fin_cases j
    · simpa [extend,rate3,shear,Fintype.sum_option,Fin.sum_univ_two,Fintype.sum_unique,
        force,vel,state,vec] using h.pde.mom_eq i 0
    · simpa [extend,rate3,shear,Fintype.sum_option,Fin.sum_univ_two,Fintype.sum_unique,
        force,vel,state,vec] using h.pde.mom_eq i 1
    simp [extend,rate3,shear,Fintype.sum_option,Fin.sum_univ_two,force,lap,vel,state,vec]
  simpa [extend,rate3,shear,Fintype.sum_option,Fin.sum_univ_two,Fintype.sum_unique,
    Fin.sum_univ_three,force,heat,dist2,PhaseAffine.dot,vel,state,vec,temp]
    using h.pde.energy_eq i

def ShearAt (G : ι → EOS) (w : ℝ → Patch ι A Unit) (d y t x : ℝ) :=
  ∀ i, Along (G i) yAxis (fun a => state ((w (y+a)).q t x i)) 0 (shear d)

theorem extend_solves (h : Solves G f (w y) t x) (hy : ShearAt G w d y t x) :
    Solves G (frame f) (extend w d y) t x := by
  refine ⟨equations d h,?_,?_,?_,?_⟩
  · intro i
    rw [←time_axis]
    exact along (h.dt i)
  · intro i
    rw [normal_axis]
    exact along (h.dx i)
  · intro j
    fin_cases j <;> simp [extend,h.side]
  intro j i
  fin_cases j
  · exact along (h.dy () i)
  exact hy i

section Budget
open Slab
variable (G f w v d y)

theorem drag_eq : drag (extend w d y) = drag (w y) := by
  funext t x
  simp [drag,friction,heat,dist2,extend,vel,state,vec,Fin.sum_univ_three,Fin.sum_univ_two]

theorem work_eq : MovingPatch.work G (frame f) (extend w d y) = MovingPatch.work G f (w y) := by
  funext t x
  simp [MovingPatch.work,compression,extend,slot,frame,normal,axis,shear,rate3,PhaseAffine.dot,
    yAxis,time,FrontHeat.p,state,vec,Fintype.sum_option,Fintype.sum_unique,
    Fin.sum_univ_three,Fin.sum_univ_two]

theorem current_eq : current G (frame f) (extend w d y) = current G f (w y) := by
  funext t x
  simp [current,densityFlux,inside,normal_axis,axis,extend,FrontHeat.flux,FrontHeat.U,
    NormalTrace.u,state,vec,Fin.sum_univ_three,Fin.sum_univ_two]

theorem store_eq : store G (extend w d y) = store G (w y) := rfl

theorem side_eq : sideFlow G (frame f) (extend w d y) = sideFlow G f (w y) := by
  funext t x
  simp [sideFlow,differential,value,extend,slot,frame,axis,shear,rate3,PhaseAffine.dot,yAxis,
    FrontHeat.p,state,vec,kinetic,Fintype.sum_unique,Fin.sum_univ_three,Fin.sum_univ_two]

theorem time_eq :
    differential G (frame f) (extend w d y) none = differential G f (w y) none := by
  funext t x
  simp [differential,value,slot,time,PhaseAffine.dot,FrontHeat.p,extend,state,rate3,
    vec,kinetic,Fin.sum_univ_three,Fin.sum_univ_two]

theorem normal_eq : differential G (frame f) (extend w d y) (some none) =
    differential G f (w y) (some none) := by
  funext t x
  simp [differential,value,slot,normal_axis,axis,PhaseAffine.dot,FrontHeat.p,extend,state,rate3,
    vec,kinetic,Fin.sum_univ_three,Fin.sum_univ_two]

theorem local_eq (ν : A → ℝ) (q : State A) :
    NormalTrace.localState (vec ν) (state q) = NormalTrace.localState ν q := by
  simp [NormalTrace.localState,NormalTrace.tang,NormalTrace.u,vec,state,
    Fin.sum_univ_three,Fin.sum_univ_two]

theorem mass_eq (ν : A → ℝ) (D : ℝ) (q : State A) :
    NormalTrace.j (vec ν) D (state q) = NormalTrace.j ν D q := by
  simp [NormalTrace.j,NormalTrace.u,vec,state,Fin.sum_univ_three,Fin.sum_univ_two]

theorem rev_eq : reversible G (frame f) (extend w d y) (extend v d y) =
    reversible G f (w y) (v y) := by
  funext x t
  simp only [reversible,frame,extend,FrontHeat.revBoth,FrontHeat.rev,neg_vec,local_eq,mass_eq]
  rfl

theorem shock_eq : heating G (frame f) (extend w d y) (extend v d y) =
    heating G f (w y) (v y) := by
  funext x t
  simp only [heating,frame,extend,FrontHeat.shockBoth,FrontHeat.shock,neg_vec,local_eq,mass_eq]
  rfl

theorem book_eq (a b l s r : ℝ) :
    book G (frame f) (extend w d y) (extend v d y) a b l s r =
    book G f (w y) (v y) a b l s r := by
  simp only [book,energy,face,store_eq,current_eq,side_eq,work_eq,rev_eq,shock_eq,drag_eq]

end Budget

open Slab Set
variable {a b l s r : ℝ}

theorem regular (h : Regular G f (w y) a b l r)
    (hy : ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, ShearAt G w d y t x) :
    Regular G (frame f) (extend w d y) a b l r := by
  refine ⟨h.time,h.space,fun t ht x hx => extend_solves (h.solves t ht x hx) (hy t ht x hx),
    h.storage,?_,?_,?_,?_,?_,?_⟩
  · rw [current_eq]; exact h.flux
  · rw [time_eq]; exact h.temporal
  · rw [normal_eq]; exact h.normal
  · rw [work_eq]; exact h.pressure
  · rw [drag_eq]; exact h.heating
  rw [side_eq]; exact h.side

theorem extend_across (h : Across G f (w y) (v y) a b l s r)
    (hl : ∀ t ∈ Icc a b, ∀ x ∈ Icc l s, ShearAt G w d y t x)
    (hr : ∀ t ∈ Icc a b, ∀ x ∈ Icc s r, ShearAt G v d y t x) :
    Across G (frame f) (extend w d y) (extend v d y) a b l s r := by
  refine ⟨regular h.left hl,regular h.right hr,fun t ht => interface d (h.front t ht),?_,?_⟩
  · rw [rev_eq]; exact h.rev
  rw [shock_eq]; exact h.heat

/-! The actual two-coordinate family. No condition on the magnitude of
the shear or the common translational velocity is needed. -/
open SlipLink (g)
open Amplify (Side planar)

def family (r D z : ℝ) (c : ℝ → ℝ) (h : I → I → ℝ) (y : ℝ) :=
  Amplify.patch r D (c y) z h

def patch (r D z : ℝ) (c : ℝ → ℝ) (h : I → I → ℝ) (d y : ℝ) :=
  extend (family r D z c h) d y

variable {z : ℝ} (hz : 0 < z) (hb : z < 1)
  (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D : ℝ) {c : ℝ → ℝ}
  (hc : HasDerivAt c d y) {h : I → I → ℝ}

theorem shift (hc : HasDerivAt c d y) :
    HasDerivAt (fun a => c (y+a)) d 0 := by
  have hi := (hasDerivAt_id' (0:ℝ)).const_add y
  have ht : HasDerivAt c d (y+0) := by rwa [add_zero]
  simpa using ht.comp 0 hi

include hz hb hc

theorem transversal (hs : Side r x) (t : ℝ) (h : I → I → ℝ) :
    ShearAt (g L hL) (family r D z c h) d y t x := by
  obtain ⟨ha,he⟩ := Amplify.argument hz hb hs
  intro i
  have hq (k : ℝ) := SlipLink.unpack D k z (Amplify.coord r z x) (Amplify.sign hs) ha he i
  have hp (k : ℝ) := (hq k).2.1
  have hv (k : ℝ) := (hq k).2.2
  refine ⟨?_,fun j => ?_,?_,fun j => ?_⟩
  · simpa [mass,NormalTrace.j,NormalTrace.u,yAxis,shear,state,vec,Fin.sum_univ_three]
      using hasDerivAt_const (0:ℝ) (0:ℝ)
  · simp [mom,mass,NormalTrace.j,NormalTrace.u,yAxis,shear,state,vec,Fin.sum_univ_three,
      FrontHeat.p,family,Amplify.patch,Amplify.field,hp]
    exact hasDerivAt_const _ _
  · simpa [total,NormalTrace.u,yAxis,shear,state,vec,Fin.sum_univ_three]
      using hasDerivAt_const (0:ℝ) (0:ℝ)
  fin_cases j
  · simp [state,vec,shear,family,Amplify.patch,Amplify.field,hv,SlipShock.velocity]
    exact hasDerivAt_const _ _
  · simp [state,vec,shear,family,Amplify.patch,Amplify.field,hv,SlipShock.velocity]
    exact shift hc
  exact hasDerivAt_const _ _

theorem solves (hs : Side r x) (t : ℝ) (hh : Law h) :
    Solves (g L hL) (frame (planar D)) (patch r D z c h d y) t x :=
  extend_solves (Amplify.solves hz hb hs L hL D (c y) t hh)
    (transversal hz hb L hL D hc hs t h)

omit hc in
theorem front (d y t : ℝ) (c : ℝ → ℝ) (h : I → I → ℝ) :
    Interface (g L hL) (frame (planar D)) (patch 1 D z c h d y) (patch (-1) D z c h d y) t 0 :=
  interface d (Amplify.face hz hb L hL D (c y) t h)

theorem across (hh : Law h) (ht : a ≤ b) (hl : l ≤ 0) (hr : 0 ≤ r) :
    Across (g L hL) (frame (planar D)) (patch 1 D z c h d y) (patch (-1) D z c h d y)
      a b l 0 r :=
  extend_across (AmplifySlab.across hz hb L hL D (c y) hh ht hl hr)
    (fun t _ _ hx => transversal hz hb L hL D hc (.inl ⟨rfl,hx.2⟩) t h)
    (fun t _ _ hx => transversal hz hb L hL D hc (.inr ⟨rfl,hx.1⟩) t h)

def curl (W : Patch I V A) (t x : ℝ) (i : I) : V → ℝ :=
  ![deriv (fun a => (W.lateral t x 0 a i).v 2) 0 - deriv (fun a => (W.lateral t x 1 a i).v 1) 0,
    deriv (fun a => (W.lateral t x 1 a i).v 0) 0 - deriv (fun a => (W.q t a i).v 2) x,
    deriv (fun a => (W.q t a i).v 1) x - deriv (fun a => (W.lateral t x 0 a i).v 0) 0]

theorem vorticity (hs : Side r x) (t : ℝ) (h : I → I → ℝ) (i : I) :
    curl (patch r D z c h d y) t x i =
      ![-d,0,Amplify.spin (Amplify.patch r D (c y) z h) t x i] := by
  have hy := transversal hz hb (fun _ => 0) (fun _ => le_rfl) D hc hs t h i
  have hv : deriv (fun a => ((patch r D z c h d y).lateral t x 1 a i).v 1) 0 = d :=
    (hy.vel_eq 1).deriv
  have hu : deriv (fun a => ((patch r D z c h d y).lateral t x 1 a i).v 0) 0 = 0 :=
    (hy.vel_eq 0).deriv
  have h0 : deriv (fun a => ((patch r D z c h d y).lateral t x 0 a i).v 2) 0 = 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv
  have h1 : deriv (fun a => ((patch r D z c h d y).q t a i).v 2) x = 0 :=
    (hasDerivAt_const x (0:ℝ)).deriv
  rw [curl,hv,hu,h0,h1,zero_sub,sub_zero]
  rfl

theorem gain (t : ℝ) (h : I → I → ℝ) (i : I) :
    let U := patch 1 D z c h d y
    let W := patch (-1) D z c h d y
    curl W t 0 i = ![-d,0,Amplify.gain z * curl U t 0 i 2] ∧
    curl U t 0 i 0 = -d ∧ curl U t 0 i 1 = 0 := by
  dsimp only
  rw [vorticity hz hb D hc (.inr ⟨rfl,le_rfl⟩),vorticity hz hb D hc (.inl ⟨rfl,le_rfl⟩),
    Amplify.gain_spin hz hb]
  exact ⟨rfl,rfl,rfl⟩

def omega2 (W : Patch I V A) (t x : ℝ) (i : I) := ∑ a, curl W t x i a ^ 2

theorem strict (t : ℝ) (h : I → I → ℝ) :
    let U := patch 1 D z c h d y
    let W := patch (-1) D z c h d y
    0 < |curl U t 0 0 2| ∧ |curl U t 0 0 2| < |curl W t 0 0 2| ∧
    omega2 U t 0 0 < omega2 W t 0 0 ∧ drag W t 0 = Amplify.gain z * drag U t 0 := by
  obtain ⟨hm,hm',_⟩ := Amplify.strict hz hb D (c y) t h
  have hu := vorticity hz hb D hc (r:=1) (x:=0) (.inl ⟨rfl,le_rfl⟩) t h 0
  have hw := vorticity hz hb D hc (r:=-1) (x:=0) (.inr ⟨rfl,le_rfl⟩) t h 0
  dsimp only
  rw [hu,hw]
  refine ⟨hm,hm',?_,?_⟩
  · simp [omega2,hu,hw,Fin.sum_univ_three]
    exact sq_lt_sq.mpr hm'
  rw [patch,patch,drag_eq,drag_eq]
  exact Amplify.gain_total hz hb D (c y) t h

theorem budget (hh : Law h) (ht : a < b) (hl : l < 0) (hr : 0 < r) :
    let U := patch 1 D z c h d y
    let W := patch (-1) D z c h d y
    let B := book (g L hL) (frame (planar D)) U W a b l 0 r
    Across (g L hL) (frame (planar D)) U W a b l 0 r ∧ B.closes ∧
    B.shock = (b-a)*(8*z^3/(2-z)) ∧
    B.drag = 6*(b-a)*(Amplify.Z 1 z l ^2 - Amplify.Z (-1) z r ^2) ∧
    0 < B.shock ∧ 0 < B.drag := by
  have ha := across hz hb L hL D hc hh ht.le hl.le hr.le
  refine ⟨ha,balance ha,?_⟩
  dsimp only [patch]
  rw [book_eq]
  exact ⟨AmplifySlab.total_shock hz hb L hL D (c y) h a b l r,
    AmplifySlab.total_drag hz hb L hL D (c y) h a b hl.le hr.le,
    AmplifySlab.positives hz hb L hL D (c y) h ht hl hr⟩

omit hc hz hb
theorem mach_eq (e : EOS) (q : State A) : FrontHeat.mach e (state q) = FrontHeat.mach e q := by
  simp [FrontHeat.mach,state,vec,Fin.sum_univ_two,Fin.sum_univ_three]

theorem u_eq (ν : A → ℝ) (q : State A) :
    NormalTrace.u (vec ν) (state q) = NormalTrace.u ν q := by
  simp [NormalTrace.u,state,vec,Fin.sum_univ_two,Fin.sum_univ_three]

/-- Prescribe an arbitrary differentiable shear profile up to an additive
constant. The laboratory Mach number is selected at one reference y and
phase. The relative normal Mach number holds on the whole front. -/
theorem all_mach (hh : Law h) {N M : ℝ} (hN : 1 < N) (hM : 0 ≤ M) (i : I)
    (y₀ : ℝ) (p : ℝ → ℝ) (hp : Differentiable ℝ p) :
    ∃ z D : ℝ, ∃ c : ℝ → ℝ,
      0 < z ∧ z < 1 ∧ Amplify.gain z = (4*N^2-1)/3 ∧
      (∀ t, FrontHeat.mach (g L hL i) ((patch 1 D z c h (deriv p y₀) y₀).q t 0 i) = M) ∧
      ∀ y, let U := patch 1 D z c h (deriv p y) y
           let W := patch (-1) D z c h (deriv p y) y
           HasDerivAt c (deriv p y) y ∧
           (∀ t, (∀ k, let Q := U.q t 0 k
                       Q.ρ*(NormalTrace.u ((frame (planar D)).ν t) Q - D)^2 /
                         ((g L hL k).γ*Q.p) = N^2) ∧
             (∀ k, curl W t 0 k = ![-deriv p y,0,Amplify.gain z * curl U t 0 k 2] ∧
               curl U t 0 k 0 = -deriv p y ∧ curl U t 0 k 1 = 0) ∧
             0 < |curl U t 0 0 2| ∧ |curl U t 0 0 2| < |curl W t 0 0 2| ∧
             omega2 U t 0 0 < omega2 W t 0 0 ∧ drag W t 0 = Amplify.gain z * drag U t 0) ∧
           ∀ a b l r : ℝ, a < b → l < 0 → 0 < r →
             let B := book (g L hL) (frame (planar D)) U W a b l 0 r
             Across (g L hL) (frame (planar D)) U W a b l 0 r ∧ B.closes ∧
             B.shock = (b-a)*(8*z^3/(2-z)) ∧
             B.drag = 6*(b-a)*(Amplify.Z 1 z l ^2 - Amplify.Z (-1) z r ^2) ∧
             0 < B.shock ∧ 0 < B.drag := by
  obtain ⟨z,D,c₀,hz,hb,hn,hm⟩ := SlipShock.prescribe hN hM i
  let c := fun y => p y - p y₀ + c₀
  have ha : 0 < z-0 := by simpa
  have he : z-0 < 1 := by simpa
  refine ⟨z,D,c,hz,hb,Amplify.gain_mach hz hb (hn 0),?_,?_⟩
  · intro t
    simp only [patch,extend,family,Amplify.patch,Amplify.field,Amplify.base,mach_eq,c,
      sub_self,zero_add]
    simpa only [sub_zero,hm] using SlipLink.mach L hL D c₀ z 0 (r:=1) (.inl rfl) ha he i
  intro y
  have hd : HasDerivAt c (deriv p y) y :=
    (((hp y).hasDerivAt).sub_const (p y₀)).add_const c₀
  refine ⟨hd,fun t => ⟨?_,gain hz hb D hd t h,strict hz hb D hd t h⟩,
    fun _ _ _ _ ht hl hr => budget hz hb L hL D hd hh ht hl hr⟩
  intro k
  simp only [patch,extend,family,Amplify.patch,Amplify.field,Amplify.base,frame,u_eq]
  simpa only [sub_zero,hn,planar] using
    SlipLink.normalMach L hL D (c y) z 0 (r:=1) (.inl rfl) ha he k

/-! Integrate each term of the internal energy balance over a rectangular
cross section. The normal and time integrals live inside each slice.
Neither shear magnitude nor transverse shape changes these six terms. -/
theorem store_shift (r z c c' : ℝ) (h : I → I → ℝ) :
    store (g L hL) (Amplify.patch r D c z h) = store (g L hL) (Amplify.patch r D c' z h) := by
  funext t x
  unfold store totalU
  refine sum_congr rfl fun i _ => ?_
  simp only [Amplify.patch,Amplify.field,SlipLink.q]
  split <;> rfl

theorem current_shift (r z c c' : ℝ) (h : I → I → ℝ) :
    current (g L hL) (planar D) (Amplify.patch r D c z h) =
    current (g L hL) (planar D) (Amplify.patch r D c' z h) := by
  funext t x
  simp only [current,densityFlux,Amplify.normal]
  refine sum_congr rfl fun i _ => ?_
  simp only [inside,FrontHeat.flux,NormalTrace.u,Fin.sum_univ_two,SlipLink.n,Amplify.patch,
    Amplify.field,SlipLink.q]
  split <;> simp [FrontHeat.U,SlipShock.velocity]

theorem book_unique {P Q : Book} (hP : P.closes) (hQ : Q.closes)
    (hs : P.start = Q.start) (hf : P.finish = Q.finish) (ho : P.outflow = Q.outflow)
    (hj : P.shock = Q.shock) (hd : P.drag = Q.drag) : P = Q := by
  have hp := hP.1
  have hq := hQ.1
  unfold Book.net Book.change at hp hq
  have hr : P.reversible = Q.reversible := by linarith only [hp,hq,hs,hf,ho,hj,hd]
  cases P
  cases Q
  rw [Book.mk.injEq]
  exact ⟨hs,hf,ho,hr,hj,hd⟩

def slice (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D z : ℝ) (c : ℝ → ℝ) (h : I → I → ℝ)
    (a b l r y : ℝ) : Book :=
  book (g L hL) (frame (planar D)) (patch 1 D z c h (deriv c y) y)
    (patch (-1) D z c h (deriv c y) y) a b l 0 r

include hz hb
theorem uniform (hh : Law h) (ht : a ≤ b) (hl : l ≤ 0) (hr : 0 ≤ r)
    (c : ℝ → ℝ) (y y' : ℝ) :
    slice L hL D z c h a b l r y = slice L hL D z c h a b l r y' := by
  simp only [slice,patch,book_eq,family]
  refine book_unique (balance (AmplifySlab.across hz hb L hL D (c y) hh ht hl hr))
    (balance (AmplifySlab.across hz hb L hL D (c y') hh ht hl hr)) ?_ ?_ ?_ ?_ ?_
  · simp only [book,energy,store_shift L hL D _ _ (c y) (c y')]
  · simp only [book,energy,store_shift L hL D _ _ (c y) (c y')]
  · simp only [book,Slab.face,current_shift L hL D _ _ (c y) (c y'),quad,AmplifySlab.side_zero]
  · rw [AmplifySlab.total_shock hz hb,AmplifySlab.total_shock hz hb]
  rw [AmplifySlab.total_drag hz hb L hL D (c y) h a b hl hr,
    AmplifySlab.total_drag hz hb L hL D (c y') h a b hl hr]

def crossSection (u₀ u₁ y₀ y₁ : ℝ) (P : ℝ → Book) : Book :=
  ⟨quad u₀ u₁ y₀ y₁ (fun _ y => (P y).start),
   quad u₀ u₁ y₀ y₁ (fun _ y => (P y).finish),
   quad u₀ u₁ y₀ y₁ (fun _ y => (P y).outflow),
   quad u₀ u₁ y₀ y₁ (fun _ y => (P y).reversible),
   quad u₀ u₁ y₀ y₁ (fun _ y => (P y).shock),
   quad u₀ u₁ y₀ y₁ (fun _ y => (P y).drag)⟩

theorem volume (hh : Law h) (ht : a < b) (hl : l < 0) (hr : 0 < r)
    (c : ℝ → ℝ) (hc : Differentiable ℝ c) {u₀ u₁ y₀ y₁ : ℝ} (hu : u₀ < u₁) (hy : y₀ < y₁) :
    let B := crossSection u₀ u₁ y₀ y₁ (slice L hL D z c h a b l r)
    let area := (u₁-u₀)*(y₁-y₀)
    B.closes ∧
    B.shock = area*((b-a)*(8*z^3/(2-z))) ∧
    B.drag = area*(6*(b-a)*(Amplify.Z 1 z l ^2 - Amplify.Z (-1) z r ^2)) ∧
    0 < B.shock ∧ 0 < B.drag := by
  let P := slice L hL D z c h a b l r
  have he : slice L hL D z c h a b l r = fun _ => P y₀ :=
    funext fun y => uniform hz hb L hL D hh ht.le hl.le hr.le c y y₀
  have hs : (P y₀).closes ∧
      (P y₀).shock = (b-a)*(8*z^3/(2-z)) ∧
      (P y₀).drag = 6*(b-a)*(Amplify.Z 1 z l ^2 - Amplify.Z (-1) z r ^2) ∧
      0 < (P y₀).shock ∧ 0 < (P y₀).drag :=
    (budget hz hb L hL D (hc y₀).hasDerivAt hh ht hl hr).2
  have hU := sub_pos.mpr hu
  have hY := sub_pos.mpr hy
  have hp := mul_pos hU (mul_pos hY hs.2.2.2.1)
  have hq := mul_pos hU (mul_pos hY hs.2.2.2.2)
  simp only [he,crossSection,quad,intervalIntegral.integral_const,smul_eq_mul]
  refine ⟨⟨?_,hp.le,hq.le⟩,?_,?_,hp,hq⟩
  · have hm := hs.1.1
    simp only [Book.net,Book.change] at hm ⊢
    simp only [←mul_sub,←mul_add,hm]
  · rw [hs.2.1,mul_assoc (u₁-u₀)]
  rw [hs.2.2.1,mul_assoc (u₁-u₀)]
end Kasumi.ShearLift
#print axioms Kasumi.ShearLift.normal_axis
#print axioms Kasumi.ShearLift.time_axis
#print axioms Kasumi.ShearLift.along
#print axioms Kasumi.ShearLift.admissible
#print axioms Kasumi.ShearLift.neg_vec
#print axioms Kasumi.ShearLift.interface
#print axioms Kasumi.ShearLift.equations
#print axioms Kasumi.ShearLift.extend_solves
#print axioms Kasumi.ShearLift.drag_eq
#print axioms Kasumi.ShearLift.work_eq
#print axioms Kasumi.ShearLift.current_eq
#print axioms Kasumi.ShearLift.store_eq
#print axioms Kasumi.ShearLift.side_eq
#print axioms Kasumi.ShearLift.time_eq
#print axioms Kasumi.ShearLift.normal_eq
#print axioms Kasumi.ShearLift.local_eq
#print axioms Kasumi.ShearLift.mass_eq
#print axioms Kasumi.ShearLift.rev_eq
#print axioms Kasumi.ShearLift.shock_eq
#print axioms Kasumi.ShearLift.book_eq
#print axioms Kasumi.ShearLift.regular
#print axioms Kasumi.ShearLift.extend_across
#print axioms Kasumi.ShearLift.shift
#print axioms Kasumi.ShearLift.transversal
#print axioms Kasumi.ShearLift.solves
#print axioms Kasumi.ShearLift.front
#print axioms Kasumi.ShearLift.across
#print axioms Kasumi.ShearLift.vorticity
#print axioms Kasumi.ShearLift.gain
#print axioms Kasumi.ShearLift.strict
#print axioms Kasumi.ShearLift.budget
#print axioms Kasumi.ShearLift.mach_eq
#print axioms Kasumi.ShearLift.u_eq
#print axioms Kasumi.ShearLift.all_mach
#print axioms Kasumi.ShearLift.store_shift
#print axioms Kasumi.ShearLift.current_shift
#print axioms Kasumi.ShearLift.book_unique
#print axioms Kasumi.ShearLift.uniform
#print axioms Kasumi.ShearLift.volume
