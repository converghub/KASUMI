import EvolveThermalReduce
import EvolveActivation
import EvolveMotionFlow
import GeneralBulkBounds

/-! WP 46. A fixed mechanical state and arbitrary conservative local powers.
The chamber uses all seventeen equations of General.Solution per phase.
The obstruction concerns this single-cell regularity requirement and
does not rule out a continuous solution of the time equations. -/
noncomputable section
namespace Kasumi.Exchange
open Set Coupled General General.Thermal Evolve EvolveMotion MeasureTheory
open scoped NNReal

section ProblemClass

abbrev Law := X → Vec → Vec
abbrev State := Flow Unit Empty Axis
abbrev Profile := X → Vec

def thermal (p : State) (x : X) : Vec := fun i => (p.field () i).e x

def material (u : Profile) (i : Axis) : Bulk.Field :=
  { liftField 0 i with e := fun x => u x i }

def install (F : Law) (u : Profile) : State :=
  { lift 0 with field := fun _ => material u, input := fun _ x => F x (u x) }

structure Chamber (F : Law) (p : State) : Prop where
  solved : Solution p
  domain : p.geo = geometry
  phases : p.phase () = ![.gas, .liquid, .solid]
  transfer : p.transfer = 0
  entropy : p.entropy = 0
  mechanical : ∀ i, (p.field () i).ρ = (fun _ => 1) ∧ (p.field () i).v = 0 ∧
    (p.field () i).pressure = (fun _ => 1) ∧ (p.field () i).q = 0 ∧
    (p.field () i).F = (fun _ => eye) ∧ (p.field () i).W = 0 ∧ (p.field () i).τ = 0
  closure : ∀ x ∈ box, p.input () x = F x (thermal p x)

def Balanced (F : Law) := ∀ x ∈ box, ∀ u, ∑ i, F x u i = 0

def ExactRate (F : Law) (u : Profile) :=
  ∀ x ∈ box, ∀ i, dx 0 (fun z => u z i) x = F x (u x) i

def Regular (F : Law) (K : ℝ≥0) :=
  Continuous (fun p : X × Vec => F p.1 p.2) ∧ ∀ x ∈ box, LipschitzWith K (F x)

def datum : Vec := ![1,4,4]
def share : Vec := ![1,-1/2,-1/2]

def speed (b : Bool) (δ : ℝ) (x : X) (u : Vec) : ℝ :=
  4 * x 0 * beta x * (Real.sqrt (δ^2 + max (u 0 - 1) 0) - if b then 0 else δ)

def law (b : Bool) (δ : ℝ) : Law := fun x u i => share i * speed b δ x u

def pulse (b : Bool) (δ : ℝ) (x : X) : ℝ :=
  if b then (beta x * (x 0)^2)^2 + 2*δ*(beta x * (x 0)^2) else 0

def path (b : Bool) (δ : ℝ) : Profile := fun x i => datum i + share i * pulse b δ x

def Trace (u : Profile) := ∀ x ∈ box, x 0 = 0 ∨ lateral x → u x = datum

end ProblemClass

section ForwardLaw

variable {F : Law} {u : Profile}

theorem material_thermal (hc : ContDiff ℝ 1 u) (i : Axis) (k : Slot) :
    ContDiff ℝ 1 ((material u i).thermal k) :=
  ((contDiff_const (c := (material u i).mass k 0)).mul (contDiff_pi.mp hc i)).add
    (contDiff_const (c := (Fin.cases 0 ((material u i).q 0) k : ℝ)))

theorem material_total (u : Profile) (i : Axis) :
    (material u i).total = (material u i).thermal := by
  funext k x
  simp [Bulk.Field.total, Bulk.Field.kinetic, material, liftField]

theorem energy_rate (F : Law) {u : Profile} (hc : ContDiff ℝ 1 u) (x : X) (i : Axis) :
    divergence ((install F u).field () i).total x = dx 0 (fun z => u z i) x := by
  change divergence (material u i).total x = _
  rw [material_total, divergence, Fin.sum_univ_succ]
  have hz (j : Axis) : dx j.succ ((material u i).thermal j.succ) x = 0 := by
    have he : (material u i).thermal j.succ = 0 := by
      funext y
      simp [Bulk.Field.thermal, Bulk.Field.mass, material, liftField]
    rw [he]
    simp [dx]
  simp only [hz, Finset.sum_const_zero, add_zero]
  have h := along ((material_thermal hc i 0).differentiable le_rfl x) 0
  refine h.unique ?_
  have ht : (material u i).thermal 0 = fun z => u z i := by
    funext y
    simp [Bulk.Field.thermal, Bulk.Field.mass, material, liftField]
  rw [ht]
  exact along ((contDiff_pi.mp hc i).differentiable le_rfl x) 0

/-- None of the sixteen mechanical residuals depends on the exchange law
or on the regularity and accuracy of the chosen energy profile. -/
theorem mechanical_rows (F : Law) (u : Profile) (x : X) (i : Axis) :
    let p := (install F u).atPoint () x i
    divergence p.field.mass x = 0 ∧
      (∀ j, divergence (p.field.momentum j) x = p.force j) ∧
      (∀ a, divergence (p.field.column a) x = 0) ∧
      ∀ j a, divergence (p.field.evolution j a) x = 0 := by
  intro p
  refine ⟨constant_divergence _ _ (fun _ _ => rfl), ?_,
    fun _ => constant_divergence _ _ (fun _ _ => rfl),
    fun _ _ => constant_divergence _ _ (fun _ _ => rfl)⟩
  intro j
  have he : p.force j = 0 := by simp [p, Flow.atPoint, install, lift, actionAt]
  rw [he]
  exact constant_divergence _ _ (fun _ _ => rfl)

theorem install_regular (F : Law) (hc : ContDiff ℝ 1 u) : RegularCurrents (install F u) where
  mass i _ k := contDiff_const (c := (material u i).mass k 0)
  momentum i j _ k := contDiff_const (c := (material u i).momentum j k 0)
  energy i _ k := by
    change ContDiff ℝ 1 ((material u i).total k)
    rw [material_total]
    exact material_thermal hc i k
  thermal i _ k := material_thermal hc i k
  piola i j _ k := contDiff_const (c := (material u i).column j k 0)
  evolution i j a _ k := contDiff_const (c := (material u i).evolution j a k 0)

theorem install_laws (hc : ContDiff ℝ 1 u) (hr : ExactRate F u)
    {x : X} (hx : x ∈ box) (i : Axis) :
    ((install F u).atPoint () x i).Laws where
  regular := {
    potential := differentiableAt_const _
    velocity _ := differentiableAt_const _
    deform _ _ := differentiableAt_const _
    m k := differentiableAt_const ((material u i).mass k x)
    p j k := differentiableAt_const ((material u i).momentum j k x)
    u k := (material_thermal hc i k).differentiable le_rfl x }
  density := one_pos
  mass := (mechanical_rows F u x i).1
  momentum := (mechanical_rows F u x i).2.1
  energy := (energy_rate F hc x i).trans (hr x hx i)
  piola := (mechanical_rows F u x i).2.2.1
  evolution := (mechanical_rows F u x i).2.2.2

theorem install_interior (hb : Balanced F) (hc : ContDiff ℝ 1 u) (hr : ExactRate F u)
    {x : X} (hx : x ∈ box) : Interior (install F u) () x where
  laws := install_laws hc hr hx
  viscosity i := (lift_viscous 0 () x i).ge
  reaction := by simp [install, lift, Paired]
  dissipate := by simp [install, lift, workAt]
  energy := hb x hx (u x)

theorem install_chamber (hb : Balanced F) (hc : ContDiff ℝ 1 u) (hr : ExactRate F u) :
    Chamber F (install F u) where
  solved := {
    geometry := variation
    cover := by
      filter_upwards [ae_restrict_mem box_closed.measurableSet] with x hx
      exact ⟨(), hx, fun _ _ => rfl⟩
    regular := install_regular F hc
    interior _ := by
      filter_upwards [ae_restrict_mem box_closed.measurableSet] with x hx
      exact install_interior hb hc hr hx
    transmission := Filter.Eventually.of_forall fun s => Empty.elim s }
  domain := rfl
  phases := rfl
  transfer := rfl
  entropy := rfl
  mechanical _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  closure _ _ := rfl

theorem install_compatible (F : Law) (u : Profile) : Compatible (install F u) where
  columns _ _ := Filter.Eventually.of_forall fun s => Empty.elim s
  matrix _ _ _ := Filter.Eventually.of_forall fun s => Empty.elim s

theorem install_finite (F : Law) (u : Profile) (φ : Scalar) : FiniteHeat (install F u) φ where
  compression := (lift_finite 0 φ).compression
  drag := (lift_finite 0 φ).drag
  visc := (lift_finite 0 φ).visc
  press := by simp [Geometry.areaOK, install, lift, geometry]
  shock := by simp [Geometry.areaOK, install, lift, geometry]
  slip := by simp [Geometry.areaOK, install, lift, geometry]

theorem install_weak (hb : Balanced F) (hc : ContDiff ℝ 1 u) (hr : ExactRate F u)
    {φ : Scalar} (h : Test box φ) : WeakSystem (install F u) φ :=
  weak_system (install_chamber hb hc hr).solved (install_compatible F u) h (install_finite F u φ)

end ForwardLaw

section Converse

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ}

theorem current_time (h : Chamber F p) (i : Axis) :
    (p.field () i).total 0 = (p.field () i).e := by
  obtain ⟨hρ,hv,_,hq,_,hW,_⟩ := h.mechanical i
  funext x
  simp [Bulk.Field.total, Bulk.Field.thermal, Bulk.Field.mass, Bulk.Field.kinetic,
    hρ, hv, hq, hW]

theorem current_space (h : Chamber F p) (i j : Axis) :
    (p.field () i).total j.succ = 0 := by
  obtain ⟨_,hv,_,hq,_,_,_⟩ := h.mechanical i
  funext x
  simp [Bulk.Field.total, Bulk.Field.thermal, Bulk.Field.mass, hv, hq]

theorem thermal_c1 (h : Chamber F p) : ContDiff ℝ 1 (thermal p) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (p.field () i).e
  rw [← current_time h i]
  exact h.solved.regular.energy i () 0

theorem thermal_rate (h : Chamber F p) (hf : Continuous (fun z : X × Vec => F z.1 z.2)) :
    ExactRate F (thermal p) := by
  have hi : ∀ᵐ x ∂volume.restrict box, Interior p () x := by
    simpa only [h.domain, geometry] using h.solved.interior ()
  intro x hx i
  have hc := ((continuous_apply i).comp hf).comp
    (continuous_id.prodMk (thermal_c1 h).continuous)
  refine Measure.eqOn_of_ae_eq (μ := volume)
    (f := dx 0 (fun z => thermal p z i)) (g := fun z => F z (thermal p z) i) ?_
    (dx_cont (contDiff_pi.mp (thermal_c1 h) i) 0).continuousOn hc.continuousOn box_dense hx
  filter_upwards [hi, ae_restrict_mem box_closed.measurableSet] with z hz hm
  have he := (hz.laws i).energy
  change divergence (p.field () i).total z = p.input () z i at he
  have hs (j : Axis) : dx j.succ ((p.field () i).total j.succ) z = 0 := by
    rw [current_space h]
    simp [dx]
  rw [h.closure z hm, divergence, Fin.sum_univ_succ, current_time h] at he
  simpa only [hs,Finset.sum_const_zero,add_zero] using he

def dynamics (F : Law) (x : X) := fun t => F (line x t)

def derivative (u : Profile) (x : X) : Vec := fun i => dx 0 (fun z => u z i) x

theorem rate_along (hu : ContDiff ℝ 1 u) (x : X) (t : ℝ) :
    HasDerivAt (fun s => u (line x s)) (derivative u (line x t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have d := along ((contDiff_pi.mp hu i).differentiable le_rfl (line x t)) 0
  simp only [line_ray] at d
  rw [← sub_self t] at d
  have h := d.comp t (h := fun s => s-t) ((hasDerivAt_id' t).sub_const t)
  simpa [Function.comp_def,derivative] using h

theorem exact_path (hu : ContDiff ℝ 1 u) (hd : ExactRate F u) (hx : x ∈ box) :
    Track (dynamics F x) 0 1 (fun t => u (line x t)) := by
  intro t ht
  exact ((rate_along hu x t).congr_deriv (funext (hd _ (line_box hx ht)))).hasDerivWithinAt

theorem fibre_lip (hf : Regular F K) (hx : x ∈ box) : Spatial (dynamics F x) K 0 1 :=
  fun _ ht => hf.2 _ (line_box hx ht)

theorem fibre_time (hf : Regular F K) (x : X) : Temporal (dynamics F x) 0 1 := by
  have hl : Continuous (line x) := continuous_pi fun j => by
    cases j using Fin.cases
    · exact continuous_id
    · exact continuous_const
  exact fun _ => (hf.1.comp (hl.prodMk continuous_const)).continuousOn

end Converse

section Existence

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ} {g h : Profile} {Y : X → ℝ → Vec}

def Prescribed (F : Law) (g h : Profile) (p : State) :=
  Chamber F p ∧ (∀ x ∈ box, x 0 = 0 → thermal p x = g x) ∧
    ∀ x ∈ box, lateral x → thermal p x = h x

def Trajectories (F : Law) (g : Profile) (Y : X → ℝ → Vec) :=
  ∀ x ∈ box, Y x 0 = g (line x 0) ∧ Track (dynamics F x) 0 1 (Y x)

def sample (Y : X → ℝ → Vec) (x : X) : Vec := Y x (x 0)

def Extends (Y : X → ℝ → Vec) := ∃ u : Profile, ContDiff ℝ 1 u ∧ EqOn u (sample Y) box

theorem trajectories (hf : Regular F K) (g : Profile) : ∃ Y, Trajectories F g Y := by
  classical
  choose y hy using fun (x : X) (hx : x ∈ box) =>
    exists_track zero_le_one (fibre_lip hf hx) (fibre_time hf x) (g (line x 0))
  refine ⟨fun x => if h : x ∈ box then y x h else 0,?_⟩
  intro x hx
  simpa only [dif_pos hx] using hy x hx

theorem fibre_match (hf : Regular F K) (hy : Trajectories F g Y) (hx : x ∈ box)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    sample Y (line x t) = Y x t := by
  obtain ⟨ha,hb⟩ := hy (line x t) (line_box hx ht)
  have hl (s : ℝ) : line (line x t) s = line x s := rfl
  have hd : dynamics F (line x t) = dynamics F x := rfl
  rw [hl] at ha
  rw [hd] at hb
  exact EvolveMotion.unique (fibre_lip hf hx) hb (hy x hx).2
    (ha.trans (hy x hx).1.symm) ht

theorem attained (hf : Regular F K) (hy : Trajectories F g Y)
    (hp : Prescribed F g h p) : EqOn (thermal p) (sample Y) box := by
  intro x hx
  have hb := exact_path (thermal_c1 hp.1) (thermal_rate hp.1 hf.1) hx
  have h0 := hp.2.1 _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl
  have he := EvolveMotion.unique (fibre_lip hf hx) hb (hy x hx).2
    (h0.trans (hy x hx).1.symm) (show x 0 ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.1⟩)
  change thermal p (line x (x 0)) = Y x (x 0) at he
  rw [line_self] at he
  exact he

theorem extension_rate (hf : Regular F K) (hy : Trajectories F g Y)
    (hc : ContDiff ℝ 1 u) (he : EqOn u (sample Y) box) : ExactRate F u := by
  intro x hx i
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u (line x t) = Y x t :=
    (he (line_box hx ht)).trans (fibre_match hf hy hx ht)
  have ht : x 0 ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.1⟩
  have hh := (uniqueDiffOn_Icc zero_lt_one _ ht).eq_deriv _
    (rate_along hc x (x 0)).hasDerivWithinAt (((hy x hx).2 _ ht).congr_of_mem h ht)
  have hu := h _ ht
  rw [line_self] at hu
  rw [dynamics,line_self,← hu] at hh
  exact congrFun hh i

/-- The trajectories exist under the state Lipschitz condition. The only
remaining obstructions are the wall trace and the joint extension in space and time. -/
theorem prescribed_iff (hb : Balanced F) (hf : Regular F K)
    (hy : Trajectories F g Y) (h : Profile) :
    (∃ p, Prescribed F g h p) ↔
      Extends Y ∧ ∀ x ∈ box, lateral x → sample Y x = h x := by
  constructor
  · rintro ⟨p,hp⟩
    have he := attained hf hy hp
    exact ⟨⟨thermal p,thermal_c1 hp.1,he⟩,fun x hx hl => (he hx).symm.trans (hp.2.2 x hx hl)⟩
  rintro ⟨⟨u,hc,he⟩,hw⟩
  refine ⟨install F u,install_chamber hb hc (extension_rate hf hy hc he),?_,
    fun x hx hl => (he hx).trans (hw x hx hl)⟩
  intro x hx ht
  have hz := (hy x hx).1
  have hl : line x 0 = x := by simpa only [ht] using line_self x
  rw [hl] at hz
  exact (he hx).trans (by rwa [sample,ht])

theorem chamber_unique (hf : Regular F K) (hp : Prescribed F g h p) (hq : Prescribed F g h q)
    (hx : x ∈ box) (i : Axis) : values p x i = values q x i := by
  obtain ⟨Z,hz⟩ := trajectories hf g
  have het := (attained hf hz hp hx).trans (attained hf hz hq hx).symm
  have he : (p.field () i).e x = (q.field () i).e x := congrFun het i
  obtain ⟨pρ,pv,pp,pq,pF,pW,pτ⟩ := hp.1.mechanical i
  obtain ⟨qρ,qv,qp,qq,qF,qW,qτ⟩ := hq.1.mechanical i
  simp only [values,pρ,pv,pp,pq,pF,pW,pτ,qρ,qv,qp,qq,qF,qW,qτ,hp.1.phases,hq.1.phases,
    hp.1.transfer,hq.1.transfer,hp.1.entropy,hq.1.entropy,hp.1.closure x hx,hq.1.closure x hx,
    he,het]

end Existence

section Residuals

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ}

/-- All three blocks of seventeen rows are checked at every space-time point. -/
def Within (F : Law) (u : Profile) (ε : ℝ) :=
  ∀ x ∈ box, ∀ i, ∀ j : Bulk.Equation, |((install F u).atPoint () x i).residuals j| ≤ ε

theorem row_identity (F : Law) (hc : ContDiff ℝ 1 u) (x : X) (i : Axis) :
    ((install F u).atPoint () x i).residuals =
      Bulk.row (derivative u x i - F x (u x) i) 0 0 0 0 := by
  obtain ⟨hm,hv,ha,hb⟩ := mechanical_rows F u x i
  unfold Bulk.Point.residuals
  rw [show ((install F u).atPoint () x i).site = x from rfl,hm]
  simp only [hv,ha,hb,sub_self]
  change Bulk.row (divergence ((install F u).field () i).total x - F x (u x) i) 0 0 0 0 = _
  rw [energy_rate F hc]
  rfl

theorem residual_iff (F : Law) (hc : ContDiff ℝ 1 u) :
    Within F u ε ↔ ∀ x ∈ box, dist (derivative u x) (F x (u x)) ≤ ε := by
  unfold Within
  simp only [row_identity F hc]
  constructor
  · intro h x hx
    have hp := h x hx 0 (.inl ())
    have hn := (abs_nonneg _).trans hp
    apply (dist_pi_le_iff hn).mpr
    intro i
    rw [Real.dist_eq]
    exact h x hx i (.inl ())
  · intro h x hx i j
    have hd := h x hx
    have he := (dist_le_pi_dist _ _ i).trans hd
    rw [Real.dist_eq] at he
    have hn := dist_nonneg.trans hd
    rcases j with j|j|j|j|j <;> simp [Bulk.row,he,hn]

theorem approximate_path (hc : ContDiff ℝ 1 u) (hr : Within F u ε) (hx : x ∈ box) :
    Approx (dynamics F x) 0 1 (fun s => u (line x s)) (fun s => derivative u (line x s)) ε :=
  ⟨fun t _ => (rate_along hc x t).continuousAt.continuousWithinAt,
    fun t _ => (rate_along hc x t).hasDerivWithinAt,
    fun _ ht => (residual_iff F hc).mp hr _ (line_box hx (Ico_subset_Icc_self ht))⟩

theorem full_bound (hf : Regular F K) (hp : Chamber F p) (hc : ContDiff ℝ 1 u)
    (hr : Within F u ε) (hd : ∀ z ∈ box, z 0 = 0 → dist (thermal p z) (u z) ≤ δ)
    (hx : x ∈ box) :
    dist (thermal p x) (u x) ≤ gronwallBound δ K ε (x 0) ∧
      dist (p.input () x) ((install F u).input () x) ≤ K * gronwallBound δ K ε (x 0) := by
  have ha := exact_path (thermal_c1 hp) (thermal_rate hp hf.1) hx
  have he := EvolveMotion.error (fibre_lip hf hx) ha (approximate_path hc hr hx)
    (hd _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl) (t := x 0) ⟨hx.1,hx.2.1⟩
  simp only [line_self,sub_zero] at he
  refine ⟨he,?_⟩
  rw [hp.closure x hx]
  exact ((hf.2 x hx).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left he K.coe_nonneg)

end Residuals

section RegularLaw

theorem law_continuous (b : Bool) (δ : ℝ) :
    Continuous (fun p : X × Vec => law b δ p.1 p.2) := by
  have ht : Continuous (fun p : X × Vec => p.1 0) := (continuous_apply _).comp continuous_fst
  have hu : Continuous (fun p : X × Vec => p.2 0) := (continuous_apply _).comp continuous_snd
  apply continuous_pi
  intro i
  exact continuous_const.mul
    (((continuous_const.mul ht).mul (beta_c1.continuous.comp continuous_fst)).mul
    ((continuous_const.add ((hu.sub continuous_const).max continuous_const)).sqrt.sub
      continuous_const))

theorem law_balanced (b : Bool) (δ : ℝ) : Balanced (law b δ) := by
  intro x _ u
  simp [law,share,Fin.sum_univ_three]
  ring

theorem law_zero : law false 0 = law true 0 := by
  funext x u i
  simp [law,speed]

theorem law_trace (b : Bool) (δ : ℝ) {x : X} (_hx : x ∈ box)
    (hs : x 0 = 0 ∨ lateral x) (u : Vec) : law b δ x u = 0 := by
  funext i
  rcases hs with h|h
  · simp [law,speed,h]
  · simp [law,speed,beta_lateral h]

theorem power_gain {x : X} (hx : x ∈ box) (i : Axis) :
    |share i| * |4 * x 0 * beta x| ≤ 4 := by
  have h : |share i| ≤ 1 := by fin_cases i <;> norm_num [share,abs_le]
  have ht : |4 * x 0 * beta x| ≤ 4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (beta_bounds hx).1,abs_of_nonneg hx.1,
      abs_of_pos (by norm_num : (0:ℝ) < 4),mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) (mul_le_one₀ hx.2.1 (beta_bounds hx).1
      (beta_bounds hx).2)
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (by simpa using ht)

theorem law_compare {x : X} (hx : x ∈ box) (b c : Bool) (δ η : ℝ) (u v : Vec) :
    dist (law b δ x u) (law c η x v) ≤
      4 * |(Real.sqrt (δ^2 + max (u 0 - 1) 0) - if b then 0 else δ) -
        (Real.sqrt (η^2 + max (v 0 - 1) 0) - if c then 0 else η)| := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,law,law,← mul_sub,speed,speed,← mul_sub,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_gain hx i) (abs_nonneg _)

theorem law_gap {δ : ℝ} (hd : 0 ≤ δ) {x : X} (hx : x ∈ box) (u : Vec) :
    dist (law true δ x u) (law false δ x u) ≤ 4*δ := by
  refine (law_compare hx _ _ _ _ _ _).trans ?_
  simp [abs_of_nonneg hd]

theorem law_limit (b : Bool) {δ : ℝ} (hd : 0 ≤ δ) {x : X} (hx : x ∈ box) (u : Vec) :
    dist (law b δ x u) (law true 0 x u) ≤ 4*δ := by
  refine (law_compare hx _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let a := max (u 0 - 1) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hl : Real.sqrt a ≤ Real.sqrt (δ^2+a) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hu : Real.sqrt (δ^2+a) ≤ δ + Real.sqrt a :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith only [Real.sq_sqrt ha,mul_nonneg hd (Real.sqrt_nonneg a)]⟩
  simp only [if_true,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero]
  rw [abs_le]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [hd,hl,hu]

theorem shifted_sqrt_lip {δ a b : ℝ} (hd : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * δ * |Real.sqrt (δ^2 + a) - Real.sqrt (δ^2 + b)| ≤ |a - b| := by
  have h₁ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := δ^2) ha)
  have h₂ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := δ^2) hb)
  rw [Real.sqrt_sq hd] at h₁ h₂
  rw [two_mul]
  refine (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (abs_nonneg _)).trans_eq ?_
  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ← abs_mul,← sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    add_sub_add_left_eq_sub]

theorem law_regular (b : Bool) {δ : ℝ} (hd : 0 < δ) :
    Regular (law b δ) (Real.toNNReal (2/δ)) := by
  refine ⟨law_continuous b δ, fun x hx => LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  refine (law_compare hx _ _ _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right,Real.coe_toNNReal _ (by positivity),div_mul_eq_mul_div,
    le_div_iff₀ hd]
  have h := (shifted_sqrt_lip hd.le (le_max_right (u 0 - 1) 0)
    (le_max_right (v 0 - 1) 0)).trans (abs_max_sub_max_le_abs _ _ _)
  rw [sub_sub_sub_cancel_right] at h
  have hp := dist_le_pi_dist u v 0
  rw [Real.dist_eq] at hp
  linarith only [h.trans hp]

end RegularLaw

section RegularSharp

theorem law_slope (b : Bool) {δ : ℝ} (hd : 0 ≤ δ) {K : ℝ≥0}
    (hk : LipschitzWith K (law b δ (center 1))) {h : ℝ} (hh : 0 < h) :
    4 ≤ K * (2 * δ + h) := by
  let r := (2 * δ + h) * h
  have hr : 0 ≤ r := by unfold r; positivity
  let u : Vec := fun _ => 1 + r
  let v : Vec := fun _ => 1
  have hdv : dist u v ≤ r := by
    apply (dist_pi_le_iff hr).mpr
    intro i
    simp [u,v,Real.dist_eq,abs_of_nonneg hr]
  have hu := (dist_le_pi_dist (law b δ (center 1) u) (law b δ (center 1) v) 0).trans
    ((hk.dist_le_mul u v).trans (mul_le_mul_of_nonneg_left hdv K.coe_nonneg))
  have hs : δ^2 + r = (δ+h)^2 := by unfold r; ring
  have ht : center 1 0 = 1 := by simp [Thermal.center]
  rw [Real.dist_eq] at hu
  simp only [law,share,speed,u,v,ht,beta_center,Matrix.cons_val_zero,one_mul,mul_one,
    add_sub_cancel_left,sub_self,max_self,max_eq_left hr,add_zero,hs,
    Real.sqrt_sq hd,Real.sqrt_sq (add_nonneg hd hh.le)] at hu
  have hh' := (le_abs_self _).trans hu
  apply le_of_mul_le_mul_right _ hh
  unfold r at hh'
  linarith only [hh']

/-- The upper Lipschitz constant is optimal even at a single space-time point. -/
theorem law_necessary (b : Bool) {δ : ℝ} (hd : 0 ≤ δ) {K : ℝ≥0}
    (hk : LipschitzWith K (law b δ (center 1))) : 2 ≤ K * δ := by
  by_contra! hb
  let h := (4 - 2 * K * δ) / (K + 1)
  have hk' := K.coe_nonneg
  have hp : 0 < (K:ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos (by linarith only [hb]) hp
  have he : h * (K + 1) = 4 - 2 * K * δ := div_mul_cancel₀ _ hp.ne'
  linarith only [law_slope b hd hk hh,he,hh]

theorem law_optimal (b : Bool) {δ : ℝ} (hd : 0 < δ) {K : ℝ≥0}
    (h : Regular (law b δ) K) : 2/δ ≤ (K : ℝ) :=
  (div_le_iff₀ hd).mpr (law_necessary b hd.le (h.2 _ (center_mem zero_le_one le_rfl)))

theorem law_singular (b : Bool) (K : ℝ≥0) :
    ¬ LipschitzWith K (law b 0 (center 1)) := by
  intro h
  have he := law_necessary b le_rfl h
  norm_num at he

theorem law_gap_sharp {δ : ℝ} (hd : 0 ≤ δ) (u : Vec) :
    dist (law true δ (center 1) u) (law false δ (center 1) u) = 4*δ := by
  refine le_antisymm (law_gap hd (center_mem zero_le_one le_rfl) _) ?_
  refine le_trans ?_ (dist_le_pi_dist _ _ 0)
  have ht : center 1 0 = 1 := by simp [Thermal.center]
  rw [Real.dist_eq]
  apply le_trans _ (le_abs_self _)
  simp [law,share,speed,beta_center,ht]
  linarith

end RegularSharp

section Paths

theorem pulse_c1 (b : Bool) (δ : ℝ) : ContDiff ℝ 1 (pulse b δ) := by
  have hc := beta_c1.mul ((contDiff_apply ℝ ℝ (0:Slot)).pow 2)
  cases b
  · exact contDiff_const
  · exact (hc.pow 2).add (contDiff_const.mul hc)

theorem path_c1 (b : Bool) (δ : ℝ) : ContDiff ℝ 1 (path b δ) :=
  contDiff_pi.mpr fun _ => contDiff_const.add (contDiff_const.mul (pulse_c1 b δ))

theorem pulse_nonneg (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) {x : X} (hx : x ∈ box) :
    0 ≤ pulse b δ x := by
  have hp := (beta_bounds hx).1
  cases b <;> simp only [pulse,Bool.false_eq_true,if_false,if_true] <;> positivity

theorem pulse_rate (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) {x : X} (hx : x ∈ box) :
    dx 0 (pulse b δ) x = speed b δ x (path b δ x) := by
  have hr : max (path b δ x 0 - 1) 0 = pulse b δ x := by
    simp [path,datum,share,max_eq_left (pulse_nonneg b hδ hx)]
  rw [speed,hr]
  cases b
  · rw [show pulse false δ = fun _ => 0 from rfl]
    simp [dx,Real.sqrt_sq hδ]
  · have hu (s : ℝ) : pulse true δ (ray 0 x s) =
        (beta x * (x 0 + s)^2)^2 + 2*δ*(beta x * (x 0 + s)^2) := by
      rw [show ray 0 x s = line x (x 0 + s) from by
        simpa only [line_self] using line_ray x (x 0) s]
      simp [pulse,beta_line,line]
    have hq : δ^2 + pulse true δ x = (δ + beta x * (x 0)^2)^2 := by
      simp only [pulse,if_true]
      ring
    rw [hq,Real.sqrt_sq (add_nonneg hδ (mul_nonneg (beta_bounds hx).1 (sq_nonneg _)))]
    apply (along ((pulse_c1 true δ).differentiable le_rfl x) 0).unique
    simp only [hu,if_true,sub_zero]
    have d := ((((hasDerivAt_id' (0:ℝ)).const_add (x 0)).pow 2).const_mul (beta x))
    convert (d.pow 2).add (d.const_mul (2*δ)) using 1
    ring

theorem path_rate (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    ExactRate (law b δ) (path b δ) := by
  intro x hx i
  apply (along ((contDiff_pi.mp (path_c1 b δ) i).differentiable le_rfl x) 0).unique
  have hd := along ((pulse_c1 b δ).differentiable le_rfl x) 0
  rw [pulse_rate b hδ hx] at hd
  exact (hd.const_mul (share i)).const_add (datum i)

theorem path_trace (b : Bool) (δ : ℝ) : Trace (path b δ) := by
  intro x _ hz
  funext i
  rcases hz with he | he
  · simp [path,pulse,he]
  · simp [path,pulse,beta_lateral he]

theorem path_total (b : Bool) (δ : ℝ) (x : X) : ∑ i, path b δ x i = 9 := by
  simp [path,datum,share,Fin.sum_univ_three]
  ring

theorem pulse_bound (b : Bool) {δ : ℝ} (hu : δ ≤ 1/2)
    {x : X} (hx : x ∈ box) : pulse b δ x ≤ 2 := by
  have ht : (x 0)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
    ((abs_of_nonneg hx.1).trans_le hx.2.1)
  have hp := mul_nonneg (beta_bounds hx).1 (sq_nonneg (x 0))
  have hq := mul_le_one₀ (beta_bounds hx).2 (sq_nonneg _) ht
  cases b
  · norm_num [pulse]
  · have hh := mul_le_one₀ (show 2*δ ≤ 1 by linarith) hp hq
    simp only [pulse,if_true]
    nlinarith only [hh,hp,hq]

theorem path_positive (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1/2)
    {x : X} (hx : x ∈ box) (i : Axis) : 0 < path b δ x i := by
  have hp := pulse_nonneg b hδ hx
  have hq := pulse_bound b hu hx
  fin_cases i <;> norm_num [path,datum,share] <;> linarith

theorem path_order (b : Bool) {δ : ℝ} (hu : δ ≤ 1/2)
    {x : X} (hx : x ∈ box) (i : Axis) : path b δ x 0 ≤ path b δ x i := by
  have hq := pulse_bound b hu hx
  fin_cases i <;> norm_num [path,datum,share] <;> linarith

theorem active_speed {δ : ℝ} (hδ : 0 ≤ δ) {x : X} (ht : 0 < x 0) (hb : 0 < beta x) :
    0 < speed true δ x (path true δ x) := by
  have hp : 0 < pulse true δ x := by
    simp only [pulse,if_true]
    positivity
  have hr : max (path true δ x 0 - 1) 0 = pulse true δ x := by
    simp [path,datum,share,max_eq_left hp.le]
  rw [speed,hr,if_pos rfl,sub_zero]
  positivity

theorem active_exchange {δ : ℝ} (hδ : 0 ≤ δ) {x : X} (ht : 0 < x 0) (hb : 0 < beta x) :
    0 < law true δ x (path true δ x) 0 ∧
    law true δ x (path true δ x) 1 < 0 ∧ law true δ x (path true δ x) 2 < 0 := by
  have h := active_speed hδ ht hb
  change 0 < 1 * speed true δ x (path true δ x) ∧
    -1/2 * speed true δ x (path true δ x) < 0 ∧
    -1/2 * speed true δ x (path true δ x) < 0
  exact ⟨by linarith,by linarith,by linarith⟩

theorem path_terminal (δ : ℝ) :
    path true δ (Thermal.center 1) 0 - path false δ (Thermal.center 1) 0 = 1 + 2*δ := by
  simp [path,pulse,datum,share,beta_center,show Thermal.center 1 0 = 1 by simp [Thermal.center]]

theorem path_volume_gap (δ : ℝ) {r : ℝ} (hr : r < 1 + 2*δ) :
    0 < volume {x ∈ box | r < path true δ x 0 - path false δ x 0} := by
  let U := {x | r < path true δ x 0 - path false δ x 0}
  have ho : IsOpen U := isOpen_lt continuous_const
    ((contDiff_pi.mp (path_c1 true δ) 0).continuous.sub
      (contDiff_pi.mp (path_c1 false δ) 0).continuous)
  have hx : Thermal.center 1 ∈ U := hr.trans_eq (path_terminal δ).symm
  obtain ⟨x,hx',hy⟩ := mem_closure_iff.mp (box_dense (center_mem zero_le_one le_rfl)) U ho hx
  apply Measure.measure_pos_of_mem_nhds volume (x := x)
  exact Filter.inter_mem (mem_interior_iff_mem_nhds.mp hy) (ho.mem_nhds hx')

/-- A common estimate of the phase energies is tested against both laws. -/
theorem pair_radius {δ R : ℝ} (hδ : 0 ≤ δ) :
    (∃ u : Profile, ∀ b i, ∀ᵐ x ∂volume.restrict box, |u x i - path b δ x i| ≤ R) ↔
      (1 + 2*δ)/2 ≤ R := by
  constructor
  · rintro ⟨u,hu⟩
    by_contra! hn
    have sep := path_volume_gap δ (r := 2*R) (by linarith)
    have hz : ∀ᵐ x ∂volume, ¬ (x ∈ box ∧ 2*R < path true δ x 0 - path false δ x 0) := by
      filter_upwards [(ae_restrict_iff' box_closed.measurableSet).mp (hu false 0),
        (ae_restrict_iff' box_closed.measurableSet).mp (hu true 0)] with x hf ht
      rintro ⟨hx,hgap⟩
      linarith only [hgap, (abs_le.mp (hf hx)).2, (abs_le.mp (ht hx)).1]
    exact sep.ne' (by simpa only [not_not] using ae_iff.mp hz)
  · intro hr
    refine ⟨fun x i => (path false δ x i + path true δ x i)/2,fun b i => ?_⟩
    filter_upwards [ae_restrict_mem box_closed.measurableSet] with x hx
    have ht : (x 0)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
      ((abs_of_nonneg hx.1).trans_le hx.2.1)
    have hp := mul_nonneg (beta_bounds hx).1 (sq_nonneg (x 0))
    have hq := mul_le_one₀ (beta_bounds hx).2 (sq_nonneg _) ht
    have hu : pulse true δ x ≤ 1 + 2*δ := by
      simp only [pulse,if_true]
      exact add_le_add (by rw [pow_two]; exact mul_le_one₀ hq hp hq)
        (mul_le_of_le_one_right (by positivity) hq)
    have hl := pulse_nonneg true hδ hx
    have hz : pulse false δ x = 0 := rfl
    cases b <;> fin_cases i <;>
      norm_num [path,hz,datum,share,abs_le] <;> constructor <;> linarith

end Paths

section Realizations

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ}

def fixedData : Profile := fun _ => datum

def exact (b : Bool) (δ : ℝ) := install (law b δ) (path b δ)

theorem installed (b : Bool) (hd : 0 ≤ δ) :
    Prescribed (law b δ) fixedData fixedData (exact b δ) :=
  ⟨install_chamber (law_balanced b δ) (path_c1 b δ) (path_rate b hd),
    fun x hx ht => path_trace b δ x hx (.inl ht),fun x hx hs => path_trace b δ x hx (.inr hs)⟩

theorem weak_installed (b : Bool) (hd : 0 ≤ δ) {φ : Scalar} (hφ : Test box φ) :
    WeakSystem (exact b δ) φ :=
  install_weak (law_balanced b δ) (path_c1 b δ) (path_rate b hd) hφ

theorem common_data (hd : 0 ≤ δ) (hx : x ∈ box) (hz : x 0 = 0 ∨ lateral x) (i : Axis) :
    values (exact true δ) x i = values (exact false δ) x i := by
  have e (b : Bool) := (installed b hd).1
  simp only [values,(e true).closure x hx,(e false).closure x hx,
    law_trace true δ hx hz,law_trace false δ hx hz]
  simp only [exact,install,material,path_trace true δ x hx hz,path_trace false δ x hx hz]

theorem singular_pair :
    ∃ p q, Prescribed (law true 0) fixedData fixedData p ∧
      Prescribed (law true 0) fixedData fixedData q ∧
      (∀ x ∈ box, x 0 = 0 ∨ lateral x → ∀ i, values p x i = values q x i) ∧
      (∀ i, ∀ x ∈ box, 0 < thermal p x i ∧ 0 < thermal q x i) ∧
      0 < volume {x ∈ box | 1/2 < thermal p x 0 - thermal q x 0} := by
  have h := installed false (le_refl (0:ℝ))
  rw [law_zero] at h
  exact ⟨exact true 0,exact false 0,installed true le_rfl,h,
    fun _ hx hz => common_data le_rfl hx hz,fun i _ hx =>
      ⟨path_positive true le_rfl (by norm_num) hx i,path_positive false le_rfl (by norm_num) hx i⟩,
    path_volume_gap 0 (by norm_num)⟩

theorem precise (b : Bool) (hd : 0 < δ)
    (hp : Prescribed (law b δ) fixedData fixedData p) (hx : x ∈ box) (i : Axis) :
    values p x i = values (exact b δ) x i :=
  chamber_unique (law_regular b hd) hp (installed b hd.le) hx i

/-- A numerical field is inserted into the very same law as the true solution. -/
theorem test_residual (hd : 0 ≤ δ) :
    Within (law true δ) (path false δ) (4*δ) := by
  apply (residual_iff _ (path_c1 false δ)).mpr
  intro x hx
  have he : derivative (path false δ) x = law false δ x (path false δ x) :=
    funext (path_rate false hd x hx)
  rw [he,dist_comm]
  exact law_gap hd hx _

theorem least_residual (hd : 0 ≤ δ) :
    IsLeast {r | Within (law true δ) (path false δ) r} (4*δ) := by
  refine ⟨test_residual hd,?_⟩
  intro r hr
  have hx := center_mem zero_le_one (le_refl (1:ℝ))
  have he : derivative (path false δ) (center 1) =
      law false δ (center 1) (path false δ (center 1)) := funext (path_rate false hd _ hx)
  have hh := (residual_iff _ (path_c1 false δ)).mp hr _ hx
  rwa [he,dist_comm,law_gap_sharp hd] at hh

theorem current_sum (F : Law) (b : Bool) (δ : ℝ) (x : X) (k : Slot) :
    (install F (path b δ)).sumCurrent Bulk.Field.total () k x = Fin.cases 9 (fun _ => 0) k := by
  simp only [Flow.sumCurrent,install,material_total]
  cases k using Fin.cases
  · simpa [Bulk.Field.thermal,Bulk.Field.mass,material,liftField] using path_total b δ x
  · simp [Bulk.Field.thermal,Bulk.Field.mass,material,liftField]

end Realizations

section Obstruction

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ}

def witnessSet := {x ∈ box | 1/2 < path true 0 x 0 - path false 0 x 0}

theorem witness_volume : 0 < volume witnessSet := path_volume_gap 0 (by norm_num)

theorem witness_gap (hd : 0 ≤ δ) (hx : x ∈ witnessSet) :
    1/2 < path true δ x 0 - path false δ x 0 := by
  have he := hx.2
  have hm := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hd)
    (mul_nonneg (beta_bounds hx.1).1 (sq_nonneg (x 0)))
  simp [path,share,pulse] at he ⊢
  linarith only [he,hm]

def Unique (F : Law) (p : State) :=
  Prescribed F fixedData fixedData p ∧
    ∀ q, Prescribed F fixedData fixedData q → ∀ x ∈ box, ∀ i, values q x i = values p x i

/-- For a single law, compare the unique solution with a numerical profile.
All errors in the initial and lateral energies and in the total current vanish. -/
structure Failure (F : Law) (p : State) (u : Profile) (ε : ℝ) : Prop where
  regular : ∃ K, Regular F K
  conservative : Balanced F
  unique : Unique F p
  weak : ∀ φ, Test box φ → WeakSystem p φ
  smooth : ContDiff ℝ 1 u
  trace : Trace u
  positive : ∀ x ∈ box, ∀ i, 0 < thermal p x i ∧ 0 < u x i
  aggregate : p.sumCurrent Bulk.Field.total = (install F u).sumCurrent Bulk.Field.total
  residual : Within F u ε
  terminal : 1 < thermal p (center 1) 0 - u (center 1) 0
  separated : ∀ x ∈ witnessSet, 1/2 < thermal p x 0 - u x 0

theorem failure (hd : 0 < δ) (hb : δ ≤ 1/2) :
    Failure (law true δ) (exact true δ) (path false δ) (4*δ) where
  regular := ⟨_,law_regular true hd⟩
  conservative := law_balanced true δ
  unique := ⟨installed true hd.le,fun _ hp _ hx => precise true hd hp hx⟩
  weak _ h := weak_installed true hd.le h
  smooth := path_c1 false δ
  trace := path_trace false δ
  positive _ hx i := ⟨path_positive true hd.le hb hx i,path_positive false hd.le hb hx i⟩
  aggregate := by
    funext c k z
    cases c
    exact (current_sum _ true _ z k).trans (current_sum _ false _ z k).symm
  residual := test_residual hd.le
  terminal := lt_of_lt_of_eq (by linarith : 1 < 1+2*δ) (path_terminal δ).symm
  separated _ hx := witness_gap hd.le hx

theorem arbitrarily_small (he : 0 < ε) :
    ∃ F p u, Failure F p u ε := by
  let r := min (1/2) (ε/4)
  have hh := failure (show 0 < r by unfold r; positivity) (min_le_left _ _)
  refine ⟨_,_,_,{ hh with residual := ?_ }⟩
  exact fun z hz i j => (hh.residual z hz i j).trans (by linarith [show r ≤ ε/4 from min_le_right _ _])

/-- No model-independent tolerance can certify even this fixed accuracy
when the state Lipschitz constants range over all finite values. -/
theorem no_uniform_tolerance :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ (F : Law) (K : ℝ≥0) (p : State) (u : Profile),
      Regular F K → Balanced F → Unique F p → ContDiff ℝ 1 u → Trace u →
      (∀ x ∈ box, ∀ i, 0 < thermal p x i ∧ 0 < u x i) →
      p.sumCurrent Bulk.Field.total = (install F u).sumCurrent Bulk.Field.total →
      Within F u ε → ∀ᵐ x ∂volume.restrict box, |thermal p x 0 - u x 0| ≤ 1/2 := by
  rintro ⟨e,he,h⟩
  obtain ⟨F,p,u,hb⟩ := arbitrarily_small he
  obtain ⟨K,hk⟩ := hb.regular
  have ha := (ae_restrict_iff' box_closed.measurableSet).mp
    (h F K p u hk hb.conservative hb.unique hb.smooth hb.trace hb.positive hb.aggregate hb.residual)
  have hn : ∀ᵐ x ∂volume, x ∉ witnessSet := by
    filter_upwards [ha] with z hz hw
    exact (not_lt.mpr ((le_abs_self _).trans (hz hw.1))) (hb.separated z hw)
  exact witness_volume.ne' (by simpa only [ae_iff,not_not] using hn)

end Obstruction

section Kink

def kinkLaw : Law := fun _ u i => share i * |u 0 - 1|

def kinkSeed (x : X) := beta x * x 1 / 4

def kinkData : Profile := fun x i => datum i + share i * kinkSeed x

def kinkOrbit (x : X) (σ t : ℝ) : Vec :=
  fun i => datum i + share i * (kinkSeed x * Real.exp (σ*t))

theorem kink_regular : Regular kinkLaw 1 := by
  constructor
  · have hu : Continuous (fun p : X × Vec => p.2 0) := (continuous_apply _).comp continuous_snd
    exact continuous_pi fun _ => continuous_const.mul (hu.sub continuous_const).abs
  · intro _ _
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    have h : |share i| ≤ 1 := by fin_cases i <;> norm_num [share,abs_le]
    refine le_trans ?_ (dist_le_pi_dist u v 0)
    rw [Real.dist_eq,Real.dist_eq,kinkLaw,kinkLaw,← mul_sub,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) h).trans ?_
    simpa using abs_abs_sub_abs_le_abs_sub (u 0 - 1) (v 0 - 1)

theorem kink_balanced : Balanced kinkLaw := by
  intro _ _ u
  simp [kinkLaw, share, Fin.sum_univ_three]
  ring

theorem kink_smooth : ContDiff ℝ 1 kinkData := by
  apply contDiff_pi.mpr
  intro _
  exact contDiff_const.add (contDiff_const.mul
    ((beta_c1.mul (contDiff_apply ℝ ℝ (1 : Slot))).div_const 4))

theorem kink_wall {x : X} (h : lateral x) : kinkData x = datum ∧ kinkLaw x datum = 0 := by
  constructor <;> funext i
  · simp [kinkData,kinkSeed,beta_lateral h]
  · simp [kinkLaw, datum]

theorem kink_initial {x : X} (hx : x ∈ box) (i : Axis) : 0 < kinkData x i := by
  have hs : |kinkSeed x| ≤ 1/4 := by
    rw [kinkSeed,abs_div,abs_mul,abs_of_nonneg (beta_bounds hx).1,
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (beta_bounds hx).2 (abs_nonneg _)
      (hx.2.2 0)) (by norm_num)
  have hh := abs_le.mp hs
  fin_cases i <;> norm_num [kinkData,datum,share] <;> linarith

theorem kink_track (x : X) {σ : ℝ} (hs : σ * kinkSeed x = |kinkSeed x|) :
    Track (dynamics kinkLaw x) 0 1 (kinkOrbit x σ) := by
  intro t _
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  have hd := ((((Real.hasDerivAt_exp (σ*t)).comp t ((hasDerivAt_id' t).const_mul σ)).const_mul
    (kinkSeed x)).const_mul (share i)).const_add (datum i)
  refine hd.congr_deriv ?_
  simp [dynamics,kinkLaw,kinkOrbit,datum,share,abs_mul,abs_of_pos (Real.exp_pos _),← hs]
  left
  ring

theorem kink_formula {p : State} (hp : Chamber kinkLaw p)
    (hi : ∀ x ∈ box, x 0 = 0 → thermal p x = kinkData x)
    {x : X} (hx : x ∈ box) {σ : ℝ} (hs : σ * kinkSeed x = |kinkSeed x|) :
    thermal p x 0 = 1 + kinkSeed x * Real.exp (σ * x 0) := by
  have h₀ : thermal p (line x 0) = kinkOrbit x σ 0 := by
    rw [hi _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl]
    funext i
    simp [kinkData,kinkOrbit,show kinkSeed (line x 0) = kinkSeed x from rfl]
  have hu := EvolveMotion.unique (fibre_lip kink_regular hx)
    (exact_path (thermal_c1 hp) (thermal_rate hp kink_regular.1) hx) (kink_track x hs)
    h₀ (show x 0 ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.1⟩)
  simpa only [line_self,kinkOrbit,show datum 0 = 1 by rfl,show share 0 = 1 by rfl,one_mul]
    using congrFun hu 0

theorem kink_ray {r : ℝ} (hr : |r| ≤ 1) :
    ray 1 (Thermal.center 1) r ∈ box ∧ kinkSeed (ray 1 (Thermal.center 1) r) = (1-r^2)*r/4 ∧
      ray 1 (Thermal.center 1) r 0 = 1 := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · simp +decide [ray,Thermal.center,basis,Pi.single_apply]
  · simp +decide [ray,Thermal.center,basis,Pi.single_apply]
  · intro j
    fin_cases j <;> simp +decide [ray,Thermal.center,basis,Pi.single_apply,hr]
  · simp +decide [kinkSeed,beta,ray,Thermal.center,basis,Pi.single_apply]
  · simp +decide [ray,Thermal.center,basis,Pi.single_apply]

theorem kink_slope (σ : ℝ) :
    HasDerivAt (fun r : ℝ => 1 + (1-r^2)*r/4 * Real.exp σ) (Real.exp σ/4) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  refine ((((((hi.pow 2).const_sub 1).mul hi).div_const 4).mul_const (Real.exp σ)).const_add 1).congr_deriv ?_
  ring

/-- A globally Lipschitz energy law can create a spatial corner despite smooth
initial energy and exact compatibility with constant side-wall values. -/
theorem kink_obstruction :
    ¬ ∃ p, Chamber kinkLaw p ∧ ∀ x ∈ box, x 0 = 0 → thermal p x = kinkData x := by
  rintro ⟨p,hp,hi⟩
  have hd := along ((contDiff_pi.mp (thermal_c1 hp) 0).differentiable le_rfl
    (Thermal.center 1)) 1
  have slope (a b σ : ℝ) (hab : a < b) (h0 : (0:ℝ) ∈ Icc a b)
      (hs : ∀ r ∈ Icc a b, |r| ≤ 1 ∧ σ*r = |r|) :
      dx 1 (fun z => thermal p z 0) (Thermal.center 1) = Real.exp σ/4 := by
    refine (uniqueDiffOn_Icc hab _ h0).eq_deriv _ hd.hasDerivWithinAt
      ((kink_slope σ).hasDerivWithinAt.congr_of_mem ?_ h0)
    intro r hr
    obtain ⟨hb,he⟩ := hs r hr
    obtain ⟨hx,hy,hz⟩ := kink_ray hb
    have hr' : 0 ≤ 1-r^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr hb)
    have ht : σ * kinkSeed (ray 1 (Thermal.center 1) r) =
        |kinkSeed (ray 1 (Thermal.center 1) r)| := by
      rw [hy, abs_div,abs_mul,abs_of_nonneg hr',abs_of_pos (by norm_num : (0:ℝ)<4),← he]
      ring
    rw [kink_formula hp hi hx ht,hy,hz,mul_one]
  have h₁ := slope (-1) 0 (-1) (by norm_num) (by simp) (fun r hr => by
    exact ⟨abs_le.mpr ⟨hr.1,hr.2.trans zero_le_one⟩,by rw [abs_of_nonpos hr.2,neg_one_mul]⟩)
  have h₂ := slope 0 1 1 (by norm_num) (by simp) (fun r hr => by
    exact ⟨(abs_of_nonneg hr.1).trans_le hr.2,by rw [abs_of_nonneg hr.1,one_mul]⟩)
  linarith only [h₁,h₂,Real.exp_lt_exp.mpr (by norm_num : (-1:ℝ)<1)]

end Kink

section KinkExtra

def kinkPick (x : X) : ℝ := if 0 ≤ kinkSeed x then 1 else -1

def kinkProfile : Profile := fun x => kinkOrbit x (kinkPick x) (x 0)

theorem kink_continuous : Continuous kinkProfile := by
  have he : kinkProfile = fun x i => datum i + share i *
      (max (kinkSeed x) 0 * Real.exp (x 0) + min (kinkSeed x) 0 * Real.exp (-(x 0))) := by
    funext x i
    rcases le_or_gt 0 (kinkSeed x) with h | h
    · simp [kinkProfile,kinkOrbit,kinkPick,h, max_eq_left h,min_eq_right h]
    · simp [kinkProfile,kinkOrbit,kinkPick,not_le.mpr h,max_eq_right h.le,min_eq_left h.le]
  have hc : Continuous kinkSeed :=
    (beta_c1.continuous.mul (continuous_apply (1:Slot))).div_const _
  rw [he]
  exact continuous_pi fun _ => continuous_const.add (continuous_const.mul
    (((hc.max continuous_const).mul (continuous_apply _).rexp).add
      ((hc.min continuous_const).mul (continuous_apply _).neg.rexp)))

theorem kink_fibres (x : X) :
    Track (dynamics kinkLaw x) 0 1 (fun t => kinkProfile (line x t)) ∧
    kinkProfile (line x 0) = kinkData x := by
  have he : (fun t => kinkProfile (line x t)) = kinkOrbit x (kinkPick x) := rfl
  constructor
  · rw [he]
    apply kink_track
    rw [kinkPick]
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (not_le.mp h)]
  · change kinkOrbit x (kinkPick x) 0 = kinkData x
    funext i
    simp [kinkOrbit,kinkData]

theorem kink_propagated_wall {x : X} (hx : lateral x) : kinkProfile x = datum := by
  funext i
  simp [kinkProfile,kinkOrbit,kinkSeed,beta_lateral hx]

theorem kink_positive {x : X} (hx : x ∈ box) (i : Axis) : 0 < kinkProfile x i := by
  have hs : |kinkSeed x| ≤ 1/4 := by
    rw [kinkSeed,abs_div,abs_mul,abs_of_nonneg (beta_bounds hx).1,
      abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (beta_bounds hx).2 (abs_nonneg _)
      (hx.2.2 0)) (by norm_num)
  have ht : |kinkPick x * x 0| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hx.1]
    have h : |kinkPick x| = 1 := by unfold kinkPick; split <;> norm_num
    rw [h,one_mul]
    exact hx.2.1
  have hb : Real.exp (kinkPick x * x 0) ≤ 3 := by
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_le ht)).2,ht]
  have he : |kinkSeed x * Real.exp (kinkPick x * x 0)| ≤ 1/4 * 3 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hs hb (Real.exp_pos _).le (by norm_num)
  have hh := abs_le.mp he
  fin_cases i <;> norm_num [kinkProfile,kinkOrbit,datum,share] <;> linarith

end KinkExtra

section KinkApprox

def rounded (η c : ℝ) := Real.sqrt (c^2 + η^2) - η

def roundedValue (η c t : ℝ) :=
  (c + rounded η c) / 2 * Real.exp t + (c - rounded η c) / 2 * Real.exp (-t)

def roundedSpeed (η c t : ℝ) :=
  (c + rounded η c) / 2 * Real.exp t - (c - rounded η c) / 2 * Real.exp (-t)

def roundedField (η : ℝ) : Profile :=
  fun x i => datum i + share i * roundedValue η (kinkSeed x) (x 0)

variable {η ε : ℝ}

theorem rounded_bounds (hη : 0 ≤ η) (c : ℝ) :
    |c| - η ≤ rounded η c ∧ rounded η c ≤ |c| := by
  have h₁ : |c| ≤ Real.sqrt (c^2+η^2) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : Real.sqrt (c^2+η^2) ≤ |c| + η := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [sq_abs c,mul_nonneg (abs_nonneg c) hη]
  exact ⟨sub_le_sub_right h₁ _,sub_le_iff_le_add.mpr h₂⟩

theorem rounded_defect (hη : 0 ≤ η) (c : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |roundedSpeed η c t - (|roundedValue η c t|)| ≤ η * Real.exp 1 := by
  have h₀ : 0 ≤ rounded η c := by
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  obtain ⟨hl,hu⟩ := rounded_bounds hη c
  unfold roundedSpeed roundedValue
  rcases le_total 0 c with h|h
  · rw [abs_of_nonneg h] at hl hu
    have hh := sub_nonneg.mpr hu
    rw [abs_of_nonneg (show 0 ≤ (c + rounded η c) / 2 * Real.exp t +
       (c - rounded η c) / 2 * Real.exp (-t) by positivity)]
    have he : (c - rounded η c) * Real.exp (-t) ≤ η * Real.exp 1 :=
      mul_le_mul (by linarith only [hl]) (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).1]))
        (Real.exp_pos _).le hη
    rw [abs_le]
    constructor <;> linarith only [he,mul_nonneg hh (Real.exp_pos (-t)).le]
  · rw [abs_of_nonpos h] at hl hu
    have hc : c + rounded η c ≤ 0 := by linarith
    have hd : c - rounded η c ≤ 0 := sub_nonpos.mpr (h.trans h₀)
    rw [abs_of_nonpos (add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc (by norm_num))
        (Real.exp_pos t).le)
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hd (by norm_num))
        (Real.exp_pos (-t)).le))]
    have he : -(c + rounded η c) * Real.exp t ≤ η * Real.exp 1 :=
      mul_le_mul (by linarith only [hl]) (Real.exp_le_exp.mpr (abs_le.mp ht).2)
        (Real.exp_pos _).le hη
    rw [abs_le]
    constructor <;> linarith only [he,mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos t).le]

theorem rounded_c1 (hη : 0 < η) : ContDiff ℝ 1 (roundedField η) := by
  have h : ContDiff ℝ 1 kinkSeed :=
    (beta_c1.mul (contDiff_apply ℝ ℝ (1:Slot))).div_const 4
  have hc : ContDiff ℝ 1 (fun x => rounded η (kinkSeed x)) :=
    (((h.pow 2).add (contDiff_const (c := η^2))).sqrt
      (fun x => (show 0 < kinkSeed x ^ 2 + η ^ 2 by positivity).ne')).sub contDiff_const
  have ht := contDiff_apply (n := 1) ℝ ℝ (0:Slot)
  apply contDiff_pi.mpr
  intro i
  exact contDiff_const.add (contDiff_const.mul
    ((((h.add hc).div_const 2).mul ht.exp).add (((h.sub hc).div_const 2).mul ht.neg.exp)))

theorem rounded_rate (hη : 0 < η) (x : X) (i : Axis) :
    derivative (roundedField η) x i = share i * roundedSpeed η (kinkSeed x) (x 0) := by
  have hd := hasDerivAt_pi.mp (rate_along (rounded_c1 hη) x (x 0)) i
  rw [line_self] at hd
  apply hd.unique
  have he (t : ℝ) : kinkSeed (line x t) = kinkSeed x := rfl
  simp only [roundedField,he,show ∀ t, line x t 0 = t from fun _ => rfl]
  have h₁ := (Real.hasDerivAt_exp (x 0)).const_mul ((kinkSeed x+rounded η (kinkSeed x))/2)
  have h₂ := ((Real.hasDerivAt_exp (-(x 0))).comp (x 0)
    (hasDerivAt_id' (x 0)).neg).const_mul ((kinkSeed x-rounded η (kinkSeed x))/2)
  refine (((h₁.add h₂).const_mul (share i)).const_add (datum i)).congr_deriv ?_
  unfold roundedSpeed
  ring

theorem rounded_initial (η : ℝ) {x : X} (ht : x 0 = 0) :
    roundedField η x = kinkData x := by
  funext i
  simp only [roundedField,ht,kinkData,roundedValue,Real.exp_zero,neg_zero]
  ring

theorem rounded_wall (hη : 0 ≤ η) {x : X} (hs : lateral x) :
    roundedField η x = datum := by
  funext i
  simp [roundedField,roundedValue,kinkSeed,beta_lateral hs,rounded,Real.sqrt_sq hη]

theorem rounded_residual (hη : 0 < η) :
    Within kinkLaw (roundedField η) (η * Real.exp 1) := by
  apply (residual_iff kinkLaw (rounded_c1 hη)).mpr
  intro x hx
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,rounded_rate hη,kinkLaw,← mul_sub,abs_mul]
  have hs : |share i| ≤ 1 := by fin_cases i <;> norm_num [share, abs_le]
  refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ?_
  have hv : roundedField η x 0 - 1 = roundedValue η (kinkSeed x) (x 0) := by
    simp [roundedField,datum,share]
  rw [hv]
  exact rounded_defect hη.le _ ((abs_of_nonneg hx.1).trans_le hx.2.1)

/-- The data are fixed and exact. For a single exchange law with
Lipschitz constant one, all 51 residuals can be uniformly arbitrarily small
even though no chamber solution attains these initial data. -/
theorem kink_approx {ε : ℝ} (he : 0 < ε) :
    ∃ u, ContDiff ℝ 1 u ∧ (∀ x ∈ box, x 0 = 0 → u x = kinkData x) ∧
      (∀ x ∈ box, lateral x → u x = datum) ∧ Within kinkLaw u ε := by
  let η := ε / Real.exp 1
  have hη : 0 < η := by unfold η; positivity
  exact ⟨_,rounded_c1 hη,fun _ _ => rounded_initial _,fun _ _ => rounded_wall hη.le,
    by simpa only [η,div_mul_cancel₀ _ (Real.exp_pos _).ne'] using rounded_residual hη⟩

end KinkApprox

section LimitField

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ} {g h : Profile} {Y : X → ℝ → Vec}

/-- Even if no joint C¹ field exists, validation against the unique
time trajectories still succeeds. -/
theorem limit_bound (hf : Regular F K) (hy : Trajectories F g Y) (hc : ContDiff ℝ 1 u)
    (hr : Within F u ε) (hd : ∀ z ∈ box, z 0 = 0 → dist (g z) (u z) ≤ δ)
    (hx : x ∈ box) : dist (sample Y x) (u x) ≤ gronwallBound δ K ε (x 0) := by
  have hi : dist (Y x 0) (u (line x 0)) ≤ δ := by
    rw [(hy x hx).1]
    exact hd _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl
  have he := EvolveMotion.error (fibre_lip hf hx) (hy x hx).2 (approximate_path hc hr hx)
    hi (t := x 0) ⟨hx.1,hx.2.1⟩
  simpa only [sample,line_self,sub_zero] using he

theorem kink_limit (hc : ContDiff ℝ 1 u) (hr : Within kinkLaw u ε)
    (hd : ∀ z ∈ box, z 0 = 0 → u z = kinkData z)
    (hx : x ∈ box) :
    dist (kinkProfile x) (u x) ≤ ε * (Real.exp (x 0) - 1) := by
  let Z : X → ℝ → Vec := fun z t => kinkProfile (line z t)
  have hz : Trajectories kinkLaw kinkData Z :=
    fun z _ => ⟨(kink_fibres z).2,(kink_fibres z).1⟩
  have he := limit_bound kink_regular hz hc hr (δ := 0)
    (fun z h h₀ => by rw [hd z h h₀,dist_self]) hx
  simpa only [sample,Z,line_self,NNReal.coe_one,gronwallBound_of_K_ne_0 one_ne_zero,
    zero_mul,zero_add,one_mul,div_one] using he

theorem kink_gap :
    (¬ ∃ p, Prescribed kinkLaw kinkData fixedData p) ∧
    ∀ ε : ℝ, 0 < ε → ∃ u, ContDiff ℝ 1 u ∧
      (∀ x ∈ box, x 0 = 0 → u x = kinkData x) ∧ (∀ x ∈ box, lateral x → u x = datum) ∧
      Within kinkLaw u ε ∧
      ∀ x ∈ box, dist (kinkProfile x) (u x) ≤ ε * (Real.exp (x 0) - 1) := by
  constructor
  · rintro ⟨p,hp⟩
    exact kink_obstruction ⟨p,hp.1,hp.2.1⟩
  intro e he
  obtain ⟨w,hc,hi,hw,hr⟩ := kink_approx he
  exact ⟨w,hc,hi,hw,hr,fun _ hx => kink_limit hc hr hi hx⟩

end LimitField

section ScalarBound

/-- Shift the square root strictly above the possible singularity before
using it in the comparison argument. -/
theorem envelope_shift {w v : ℝ → ℝ} {b δ a t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (ha : δ < a) (hw : w 0 = 0)
    (hn : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ w s)
    (h : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt w (v s) s ∧ 0 ≤ v s ∧
      v s ≤ 4*s*b*Real.sqrt (δ^2 + max (w s) 0))
    (ht : t ∈ Icc (0:ℝ) 1) : w t ≤ (b*t^2)^2 + 2*a*(b*t^2) := by
  let f := fun s => Real.sqrt (a^2 + w s) - b*s^2
  let g := fun s => v s / (2 * Real.sqrt (a^2 + w s)) - b*(2*s)
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < a^2 + w s :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (hd.trans_lt ha)) (hn s hs)
  have hf (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt f (g s) s := by
    have hu : HasDerivAt (fun u => u^2) (2*s) s := by
      simpa using (hasDerivAt_id' s).pow 2
    exact (((h s hs).1.const_add (a^2)).sqrt (hp s hs).ne').sub (hu.const_mul b)
  have hg (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : g s ≤ 0 := by
    have hv := (h s hs).2.2
    rw [max_eq_left (hn s hs)] at hv
    have hu := Real.sqrt_le_sqrt (add_le_add
      ((sq_le_sq₀ hd (hd.trans ha.le)).mpr ha.le) (le_refl (w s)))
    have hh : 0 ≤ 4*s*b := mul_nonneg (mul_nonneg (by norm_num) hs.1) hb
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr (hp s hs)))).mpr
    exact (hv.trans (mul_le_mul_of_nonneg_left hu hh)).trans_eq (by ring)
  have hm : AntitoneOn f (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => hg s (interior_subset hs))
  have hu := hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  simp only [f, hw, add_zero, Real.sqrt_sq (hd.trans ha.le), zero_pow (by norm_num : 2 ≠ 0),
    mul_zero,sub_zero] at hu
  have he := (Real.sqrt_le_iff.mp (sub_le_iff_le_add.mp hu)).2
  linarith only [he]

/-- The comparison stays valid for a vanishing regularization. -/
theorem scalar_envelope {w v : ℝ → ℝ} {b δ t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hw : w 0 = 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt w (v s) s ∧ 0 ≤ v s ∧
      v s ≤ 4*s*b*Real.sqrt (δ^2 + max (w s) 0))
    (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ w t ∧ w t ≤ (b*t^2)^2 + 2*δ*(b*t^2) := by
  have hm : MonotoneOn w (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (h s hs).1.continuousAt.continuousWithinAt)
      (fun s hs => (h s (interior_subset hs)).1.hasDerivWithinAt)
      (fun s hs => (h s (interior_subset hs)).2.1)
  have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ w s :=
    hw.symm.trans_le (hm (left_mem_Icc.mpr zero_le_one) hs hs.1)
  have hh : Ioi δ ⊆ {a | w t ≤ (b*t^2)^2 + 2*a*(b*t^2)} :=
    fun _ ha => envelope_shift hb hd ha hw hn h ht
  have hc : Continuous (fun a : ℝ => (b*t^2)^2 + 2*a*(b*t^2)) :=
    continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
  have hδ : δ ∈ closure (Ioi δ) := by
    rw [closure_Ioi]
    exact le_refl δ
  exact ⟨hn t ht, closure_minimal hh (isClosed_le continuous_const hc) hδ⟩

end ScalarBound

section UncertainPower

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ}

/-- A band of constitutive laws. Only the upper rate, the direction of
exchange and continuity are prescribed. The selected state may be nonunique. -/
structure RangeLaw (δ : ℝ) (F : Law) : Prop where
  cont : Continuous (fun z : X × Vec => F z.1 z.2)
  aligned : ∀ x ∈ box, ∀ u i, F x u i = share i * F x u 0
  bound : ∀ x ∈ box, ∀ u, F x u 0 ∈ Icc 0 (speed true δ x u)

def Candidates (δ : ℝ) (p : State) :=
  ∃ F, RangeLaw δ F ∧ Prescribed F fixedData fixedData p

theorem range_balanced (hf : RangeLaw δ F) : Balanced F := by
  intro z hz w
  have he := hf.aligned z hz w
  rw [Fin.sum_univ_three,he 1,he 2]
  rw [show share 1 = -1/2 from rfl,show share 2 = -1/2 from rfl]
  ring

theorem endpoints (hd : 0 ≤ δ) (b : Bool) : RangeLaw δ (law b δ) where
  cont := law_continuous b δ
  aligned _ _ _ _ := by simp [law,share]
  bound z hz w := by
    have ht := hz.1
    have hb := (beta_bounds hz).1
    have hh : δ ≤ Real.sqrt (δ^2 + max (w 0 - 1) 0) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (le_max_right _ _))
    simp only [law,share,Matrix.cons_val_zero,one_mul,mem_Icc]
    unfold speed
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ?_),
      mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)⟩
    · cases b <;> simp [hh,Real.sqrt_nonneg]
    · cases b <;> simp [hd]

theorem endpoint_candidate (hd : 0 ≤ δ) (b : Bool) : Candidates δ (exact b δ) :=
  ⟨_,endpoints hd b,installed b hd⟩

theorem chamber_line (hf : RangeLaw δ F) (hp : Chamber F p) (hx : x ∈ box)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (i : Axis) :
    HasDerivAt (fun t => thermal p (line x t) i)
      (F (line x s) (thermal p (line x s)) i) s :=
  (hasDerivAt_pi.mp (rate_along (thermal_c1 hp) x s) i).congr_deriv
    (thermal_rate hp hf.cont _ (line_box hx hs) i)

theorem share_relation (hf : RangeLaw δ F) (hp : Prescribed F fixedData fixedData p)
    (hx : x ∈ box) (i : Axis) :
    thermal p x i = datum i + share i * (thermal p x 0 - 1) := by
  let f := fun s => thermal p (line x s) i - share i * (thermal p (line x s) 0 - 1)
  have hh (s : ℝ) (hs : s ∈ uIcc (0:ℝ) (x 0)) : HasDerivAt f 0 s := by
    rw [uIcc_of_le hx.1] at hs
    have ht : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans hx.2.1⟩
    have hd := chamber_line hf hp.1 hx ht
    exact ((hd i).sub (((hd 0).sub_const 1).const_mul (share i))).congr_deriv
      (sub_eq_zero.mpr (hf.aligned _ (line_box hx ht) _ i))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := fun _ => (0:ℝ)) (a := 0) (b := x 0) hh intervalIntegrable_const
  have h0 : thermal p (line x 0) = datum := hp.2.1 _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl
  simp only [intervalIntegral.integral_zero,f,line_self,h0,show datum 0 = 1 from rfl,
    sub_self,mul_zero,sub_zero] at he
  linarith only [he]

theorem controlled_flow (hf : RangeLaw δ F)
    (hp : Prescribed F fixedData fixedData p) (hx : x ∈ box) :
    let w := fun s => thermal p (line x s) 0 - 1
    let v := fun s => F (line x s) (thermal p (line x s)) 0
    w 0 = 0 ∧ ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt w (v s) s ∧ 0 ≤ v s ∧
      v s ≤ 4*s*beta x*Real.sqrt (δ^2 + max (w s) 0) := by
  intro w v
  constructor
  · have h0 := hp.2.1 _ (line_box hx (left_mem_Icc.mpr zero_le_one)) rfl
    rw [show w 0 = thermal p (line x 0) 0 - 1 from rfl,h0]
    exact sub_self _
  intro s hs
  have h := hf.bound _ (line_box hx hs) (thermal p (line x s))
  refine ⟨(chamber_line hf hp.1 hx hs 0).sub_const 1,h.1,?_⟩
  simpa only [v,w,speed,if_true,sub_zero,beta_line,show line x s 0 = s from rfl] using h.2

end UncertainPower

section Enclosures

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ}

def ceiling (δ : ℝ) (x : X) := speed true δ x (path true δ x)

/-- All candidate energy vectors and all power vectors lie on two line
segments. The same two exact histories attain their endpoints everywhere. -/
theorem box_envelope (hd : 0 ≤ δ) (hc : Candidates δ p) (hx : x ∈ box) :
    ∃ w ∈ Icc 0 (pulse true δ x), ∃ r ∈ Icc 0 (ceiling δ x),
      (∀ i, thermal p x i = datum i + share i * w) ∧
      ∀ i, p.input () x i = share i * r := by
  obtain ⟨F,hf,hp⟩ := hc
  obtain ⟨hi,hh⟩ := controlled_flow hf hp hx
  have hw := scalar_envelope (beta_bounds hx).1 hd hi hh
    (show x 0 ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.1⟩)
  rw [line_self] at hw
  have hb := hf.bound x hx (thermal p x)
  refine ⟨thermal p x 0 - 1,hw,F x (thermal p x) 0,⟨hb.1,hb.2.trans ?_⟩,
    share_relation hf hp hx,?_⟩
  · have ht := hx.1
    have hg := (beta_bounds hx).1
    unfold ceiling speed
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by positivity)
    have h' : thermal p x 0 - 1 ≤ path true δ x 0 - 1 := by
      simpa only [path,show datum 0 = 1 from rfl,show share 0 = 1 from rfl,one_mul,
        add_sub_cancel_left] using (show thermal p x 0 - 1 ≤ pulse true δ x from hw.2)
    exact Real.sqrt_le_sqrt (add_le_add le_rfl (max_le_max h' le_rfl))
  · rw [hp.1.closure x hx]
    exact hf.aligned x hx _

theorem power_endpoints (hd : 0 ≤ δ) (_hx : x ∈ box) (b : Bool) (i : Axis) :
    (exact b δ).input () x i = share i * (if b then ceiling δ x else 0) := by
  cases b
  · change share i * speed false δ x (path false δ x) = share i * 0
    simp [speed,path,pulse,datum,Real.sqrt_sq hd]
  · rfl

theorem segment_error {a b M y R w : ℝ} (hw : w ∈ Icc 0 M)
    (hl : |y - a| ≤ R) (hu : |y - (a+b*M)| ≤ R) : |y - (a+b*w)| ≤ R := by
  rw [abs_le] at hl hu ⊢
  rcases le_total 0 b with hb|hb
  · constructor <;> linarith only [hl,hu,mul_nonneg hb hw.1,mul_le_mul_of_nonneg_left hw.2 hb]
  · constructor <;> linarith only [hl,hu,mul_nonpos_of_nonpos_of_nonneg hb hw.1,
      mul_le_mul_of_nonpos_left hw.2 hb]

end Enclosures

section OptimalRecovery

variable {F G : Law} {p q : State} {u v : Profile} {x : X} {K : ℝ≥0} {δ ε : ℝ}

/-- Exact tests for any proposed approximations of the energy and power.
The radii may differ by point, component and quantity. -/
theorem energy_endpoints (hd : 0 ≤ δ) (hx : x ∈ box) (i : Axis) (y R : ℝ) :
    (∀ p, Candidates δ p → |y - thermal p x i| ≤ R) ↔
      ∀ b, |y - path b δ x i| ≤ R := by
  refine ⟨fun h b => h _ (endpoint_candidate hd b),?_⟩
  intro h p hp
  obtain ⟨w,hw,_,_,he,-⟩ := box_envelope hd hp hx
  rw [he]
  exact segment_error hw (by simpa [path,pulse] using h false) (h true)

theorem rate_endpoints (hd : 0 ≤ δ) (hx : x ∈ box) (i : Axis) (y R : ℝ) :
    (∀ p, Candidates δ p → |y - p.input () x i| ≤ R) ↔
      ∀ b, |y - (exact b δ).input () x i| ≤ R := by
  refine ⟨fun h b => h _ (endpoint_candidate hd b),?_⟩
  intro h p hp
  obtain ⟨_,_,r,hr,-,he⟩ := box_envelope hd hp hx
  rw [he]
  have hl := h false
  have hu := h true
  simp only [power_endpoints hd hx, Bool.false_eq_true,if_false,if_true,mul_zero] at hl hu
  simpa only [zero_add] using segment_error (a := 0) (b := share i) hr hl (by
    simpa only [zero_add] using hu)

def Covers (p : State) (u : Profile) (R : ℝ) :=
  ∀ i, ∀ᵐ x ∂volume.restrict box, |u x i - thermal p x i| ≤ R

theorem endpoint_covers {R : ℝ} {b : Bool} (h : Covers (exact b δ) u R) :
    ∀ i, ∀ᵐ x ∂volume.restrict box, |u x i - path b δ x i| ≤ R := by
  intro i
  filter_upwards [h i] with x hx
  exact hx

theorem covers_iff (hd : 0 ≤ δ) (u : Profile) (R : ℝ) :
    (∀ p, Candidates δ p → Covers p u R) ↔
      ∀ b i, ∀ᵐ x ∂volume.restrict box, |u x i - path b δ x i| ≤ R := by
  refine ⟨fun h b => endpoint_covers (h _ (endpoint_candidate hd b)),?_⟩
  intro h p hp i
  filter_upwards [ae_restrict_mem box_closed.measurableSet,h false i,h true i] with z hz hl hu
  exact (energy_endpoints hd hz i (u z i) R).mpr (by intro b; cases b; exact hl; exact hu) p hp

theorem class_radius {R : ℝ} (hd : 0 ≤ δ) :
    (∃ u, ∀ p, Candidates δ p → Covers p u R) ↔ (1+2*δ)/2 ≤ R :=
  (exists_congr (fun u => covers_iff hd u R)).trans (pair_radius hd)

/-- For the singular law alone, the same two endpoints remain admissible.
This quantifies over every solution with these traces. -/
theorem singular_radius (R : ℝ) :
    (∃ u, ∀ p, Prescribed (law true 0) fixedData fixedData p → Covers p u R) ↔ 1/2 ≤ R := by
  have he : (1 + 2*(0:ℝ))/2 = 1/2 := by norm_num
  constructor
  · rintro ⟨u,hu⟩
    rw [← he,← pair_radius (le_refl (0:ℝ))]
    refine ⟨u,fun b => ?_⟩
    have hp := installed b (le_refl (0:ℝ))
    have hh : law b 0 = law true 0 := by cases b; exact law_zero; rfl
    rw [hh] at hp
    exact endpoint_covers (hu _ hp)
  · intro hr
    obtain ⟨u,hu⟩ := (class_radius (le_refl (0:ℝ))).mpr (he.trans_le hr)
    exact ⟨u,fun p hp => hu p ⟨_,endpoints le_rfl true,hp⟩⟩

end OptimalRecovery

end Kasumi.Exchange
end

#print axioms Kasumi.Exchange.material_thermal
#print axioms Kasumi.Exchange.material_total
#print axioms Kasumi.Exchange.energy_rate
#print axioms Kasumi.Exchange.mechanical_rows
#print axioms Kasumi.Exchange.install_regular
#print axioms Kasumi.Exchange.install_laws
#print axioms Kasumi.Exchange.install_interior
#print axioms Kasumi.Exchange.install_chamber
#print axioms Kasumi.Exchange.install_compatible
#print axioms Kasumi.Exchange.install_finite
#print axioms Kasumi.Exchange.install_weak
#print axioms Kasumi.Exchange.current_time
#print axioms Kasumi.Exchange.current_space
#print axioms Kasumi.Exchange.thermal_c1
#print axioms Kasumi.Exchange.thermal_rate
#print axioms Kasumi.Exchange.rate_along
#print axioms Kasumi.Exchange.exact_path
#print axioms Kasumi.Exchange.fibre_lip
#print axioms Kasumi.Exchange.fibre_time
#print axioms Kasumi.Exchange.trajectories
#print axioms Kasumi.Exchange.fibre_match
#print axioms Kasumi.Exchange.attained
#print axioms Kasumi.Exchange.extension_rate
#print axioms Kasumi.Exchange.prescribed_iff
#print axioms Kasumi.Exchange.chamber_unique
#print axioms Kasumi.Exchange.row_identity
#print axioms Kasumi.Exchange.residual_iff
#print axioms Kasumi.Exchange.approximate_path
#print axioms Kasumi.Exchange.full_bound
#print axioms Kasumi.Exchange.law_continuous
#print axioms Kasumi.Exchange.law_balanced
#print axioms Kasumi.Exchange.law_zero
#print axioms Kasumi.Exchange.law_trace
#print axioms Kasumi.Exchange.power_gain
#print axioms Kasumi.Exchange.law_compare
#print axioms Kasumi.Exchange.law_gap
#print axioms Kasumi.Exchange.law_limit
#print axioms Kasumi.Exchange.shifted_sqrt_lip
#print axioms Kasumi.Exchange.law_regular
#print axioms Kasumi.Exchange.law_slope
#print axioms Kasumi.Exchange.law_necessary
#print axioms Kasumi.Exchange.law_optimal
#print axioms Kasumi.Exchange.law_singular
#print axioms Kasumi.Exchange.law_gap_sharp
#print axioms Kasumi.Exchange.pulse_c1
#print axioms Kasumi.Exchange.path_c1
#print axioms Kasumi.Exchange.pulse_nonneg
#print axioms Kasumi.Exchange.pulse_rate
#print axioms Kasumi.Exchange.path_rate
#print axioms Kasumi.Exchange.path_trace
#print axioms Kasumi.Exchange.path_total
#print axioms Kasumi.Exchange.pulse_bound
#print axioms Kasumi.Exchange.path_positive
#print axioms Kasumi.Exchange.path_order
#print axioms Kasumi.Exchange.active_speed
#print axioms Kasumi.Exchange.active_exchange
#print axioms Kasumi.Exchange.path_terminal
#print axioms Kasumi.Exchange.path_volume_gap
#print axioms Kasumi.Exchange.pair_radius
#print axioms Kasumi.Exchange.installed
#print axioms Kasumi.Exchange.weak_installed
#print axioms Kasumi.Exchange.common_data
#print axioms Kasumi.Exchange.singular_pair
#print axioms Kasumi.Exchange.precise
#print axioms Kasumi.Exchange.test_residual
#print axioms Kasumi.Exchange.least_residual
#print axioms Kasumi.Exchange.current_sum
#print axioms Kasumi.Exchange.witness_volume
#print axioms Kasumi.Exchange.witness_gap
#print axioms Kasumi.Exchange.failure
#print axioms Kasumi.Exchange.arbitrarily_small
#print axioms Kasumi.Exchange.no_uniform_tolerance
#print axioms Kasumi.Exchange.kink_regular
#print axioms Kasumi.Exchange.kink_balanced
#print axioms Kasumi.Exchange.kink_smooth
#print axioms Kasumi.Exchange.kink_wall
#print axioms Kasumi.Exchange.kink_initial
#print axioms Kasumi.Exchange.kink_track
#print axioms Kasumi.Exchange.kink_formula
#print axioms Kasumi.Exchange.kink_ray
#print axioms Kasumi.Exchange.kink_slope
#print axioms Kasumi.Exchange.kink_obstruction
#print axioms Kasumi.Exchange.kink_continuous
#print axioms Kasumi.Exchange.kink_fibres
#print axioms Kasumi.Exchange.kink_propagated_wall
#print axioms Kasumi.Exchange.kink_positive
#print axioms Kasumi.Exchange.rounded_bounds
#print axioms Kasumi.Exchange.rounded_defect
#print axioms Kasumi.Exchange.rounded_c1
#print axioms Kasumi.Exchange.rounded_rate
#print axioms Kasumi.Exchange.rounded_initial
#print axioms Kasumi.Exchange.rounded_wall
#print axioms Kasumi.Exchange.rounded_residual
#print axioms Kasumi.Exchange.kink_approx
#print axioms Kasumi.Exchange.limit_bound
#print axioms Kasumi.Exchange.kink_limit
#print axioms Kasumi.Exchange.kink_gap
#print axioms Kasumi.Exchange.envelope_shift
#print axioms Kasumi.Exchange.scalar_envelope
#print axioms Kasumi.Exchange.range_balanced
#print axioms Kasumi.Exchange.endpoints
#print axioms Kasumi.Exchange.endpoint_candidate
#print axioms Kasumi.Exchange.chamber_line
#print axioms Kasumi.Exchange.share_relation
#print axioms Kasumi.Exchange.controlled_flow
#print axioms Kasumi.Exchange.box_envelope
#print axioms Kasumi.Exchange.power_endpoints
#print axioms Kasumi.Exchange.segment_error
#print axioms Kasumi.Exchange.energy_endpoints
#print axioms Kasumi.Exchange.rate_endpoints
#print axioms Kasumi.Exchange.endpoint_covers
#print axioms Kasumi.Exchange.covers_iff
#print axioms Kasumi.Exchange.class_radius
#print axioms Kasumi.Exchange.singular_radius
