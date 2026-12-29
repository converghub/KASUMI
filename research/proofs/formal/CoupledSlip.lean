import CoupledSeams

/-! Two conducting shear layers meeting on the stationary plane x₂ = 0.
Interface resistance and Newtonian shear viscosity vary together.
The caloric law is e = θ, with unit density. For positive conductivity k
the temperature profile uses r = β/k. -/
noncomputable section
namespace Kasumi.Coupled.Sliding
open Finset PhaseAffine

/-- y is the second spatial coordinate. The offset c selects the layer. -/
def temperature (T r c : ℝ) : Scalar := fun z =>
  T - r * ((z 2)^2 / 2 + c * z 2)

def layer (T β r c : ℝ) : Body where
  ρ := fun _ => 1
  e := temperature T r c
  p := fun _ => 1
  θ := temperature T r c
  v := fun z => ![z 2+c,0,0]
  F := fun z => shearMap (z 0)
  q := fun z => ![0,β*(z 2+c),0]
  W := fun _ => 0
  P := fun _ _ _ => 0
  μ := fun _ => β
  ζ := fun _ => 0
  solid := false

variable (T β r c : ℝ) (z : X)

theorem velocity (i : Axis) :
    DifferentiableAt ℝ (fun x => (layer T β r c).v x i) z := by
  fin_cases i
  · exact (differentiableAt_apply 2 z).add_const c
  · exact differentiableAt_const _
  · exact differentiableAt_const _

theorem gradient : grad (layer T β r c) z = shearGrad := by
  funext i j
  change dx j.succ (fun x => (layer T β r c).v x i) z = shearGrad i j
  apply (along (velocity T β r c z i) j.succ).unique
  fin_cases i
  · have h := (((hasDerivAt_id' (0:ℝ)).mul_const (basis j.succ 2)).const_add (z 2)).add_const c
    apply h.congr_deriv
    fin_cases j <;> simp +decide [basis,Pi.single_apply,shearGrad]
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

def sigma (β : ℝ) : Mat := ![![-1,β,0],![β,-1,0],![0,0,-1]]

theorem stress_eq : stress (layer T β r c) z = sigma β := by
  funext i j
  rw [stress,gradient]
  fin_cases i <;> fin_cases j <;>
    norm_num [layer,elastic,shearGrad,sigma,Contact.last3,Fin.sum_univ_three,sym] <;> ring

theorem viscous_rate : viscosity (layer T β r c) z = β := by
  rw [viscosity,gradient]
  simp +decide [layer,diss,sym,shearGrad,Fin.sum_univ_three]
  ring

theorem temp_diff : DifferentiableAt ℝ (temperature T β c) z := by
  have h := differentiableAt_apply (𝕜 := ℝ) 2 z
  unfold temperature
  simp only [div_eq_mul_inv]
  exact ((((h.pow 2).mul_const ((2 : ℝ)⁻¹)).add (h.const_mul c)).const_mul β).const_sub T

theorem fourier (j : Axis) :
    (layer T β β c).q z j = -dx j.succ (layer T β β c).θ z := by
  rw [eq_neg_iff_add_eq_zero,add_comm,←eq_neg_iff_add_eq_zero]
  apply (along (temp_diff T β c z) j.succ).unique
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const (basis j.succ 2)).const_add (z 2)
  have a := ((((h.pow 2).div_const (2 : ℝ)).add (h.const_mul c)).const_mul β).const_sub T
  apply a.congr_deriv
  fin_cases j <;> simp +decide [basis,Pi.single_apply,layer,Contact.last3]

theorem regular : Regular (layer T β r c) z := by
  have m (k : Slot) : DifferentiableAt ℝ (mass (layer T β r c) k) z := by
    cases k using Fin.cases with
    | zero =>
      unfold mass
      simp only [Fin.cases_zero,layer]
      exact differentiableAt_const _
    | succ i =>
      unfold mass
      simpa only [Fin.cases_succ,layer,one_mul] using velocity T β r c z i
  have p (i : Axis) (k : Slot) : DifferentiableAt ℝ (momentum (layer T β r c) i k) z := by
    unfold momentum traction
    simp only [stress_eq]
    exact ((m k).mul (velocity T β r c z i)).sub (differentiableAt_const _)
  have u (k : Slot) : DifferentiableAt ℝ (thermal (layer T β r c) k) z := by
    apply ((m k).mul (temp_diff T r c z)).add
    fin_cases k
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact ((differentiableAt_apply 2 z).add_const c).const_mul β
    · exact differentiableAt_const _
  refine ⟨potential_zero,velocity T β r c z,?_,m,p,u,?_⟩
  · intro i a
    exact ((differentiableAt_apply 0 z).mul_const (shearGrad i a)).const_add (eye i a)
  intro k
  have d : DifferentiableAt ℝ (kinetic (layer T β r c)) z := by
    unfold kinetic
    simp only [div_eq_mul_inv]
    exact (DifferentiableAt.sum (u := univ) (A := fun i x => ((layer T β r c).v x i)^2)
      (fun i _ => (velocity T β r c z i).pow 2)).mul_const ((2 : ℝ)⁻¹)
  exact ((u k).add ((m k).mul (d.const_sub 0))).add
    (DifferentiableAt.sum (u := univ) fun i _ => (p i k).mul (velocity T β r c z i))

/-- A current depending only on y has zero divergence when its
normal component is constant. -/
theorem layer_divergence (C : Current)
    (hc : ∀ k, DifferentiableAt ℝ (C k) z)
    (hp : ∀ k (x y : X), x 2 = y 2 → C k x = C k y)
    (hn : ∀ x y, C 2 x = C 2 y) : divergence C z = 0 := by
  refine sum_eq_zero fun k _ => ?_
  apply (along (hc k) k).unique
  have a : (fun s => C k (ray k z s)) = fun _ : ℝ => C k z := by
    funext s
    by_cases e : k = 2
    · subst k
      apply hn
    exact hp k _ _ (by simp [ray,basis,Pi.single_apply,Ne.symm e])
  rw [a]
  exact hasDerivAt_const _ _

theorem normal_total : total (layer T β r c) 2 z = 0 := by
  rw [total_formula]
  simp only [thermal,mass,traction,stress_eq]
  change (1:ℝ) * 0 * temperature T r c z + β * (z 2 + c) +
    1 * 0 * (0 + kinetic (layer T β r c) z) -
    ∑ i, sigma β i 1 * ![z 2 + c,0,0] i = 0
  simp [Fin.sum_univ_three,sigma,Contact.last3]

theorem advected (i j : Axis) :
    advect (layer T β r c) z i j = (layer T β r c).ρ z *
      stretch (grad (layer T β r c) z) ((layer T β r c).F z) i j := by
  have d (k : Slot) :
      dF (layer T β r c) k z i j = stretch shearGrad (shearMap (z 0)) i j * basis k 0 := by
    apply (along ((regular T β r c z).deform i j) k).unique
    have h := ((hasDerivAt_id' (0:ℝ)).mul_const (basis k 0)).const_add (z 0)
    have he : HasDerivAt (fun x => z 0 + x * basis k 0) (basis k 0) 0 := by simpa using h
    apply ((shear_path (z 0 + 0 * basis k 0) i j).comp (0:ℝ) he).congr_deriv
    simp
  rw [gradient]
  simp only [advect,d,Fin.sum_univ_four]
  simp +decide [basis,Pi.single_apply,mass,layer]

theorem equations (hβ : 0 ≤ β) : Equations (layer T β r c) z 0 0 := by
  have h := regular T β r c z
  refine ⟨h,zero_lt_one,hβ,le_rfl,?_,?_,?_,advected T β r c z⟩
  · refine layer_divergence z _ h.m ?_ ?_
    · intro k x y he
      simp [mass,layer,he]
    intros
    rfl
  · intro i
    rw [Pi.zero_apply, neg_zero]
    refine layer_divergence z _ (h.p i) ?_ ?_
    · intro k x y he
      simp only [momentum,mass,traction,stress_eq]
      simp only [layer,he]
    intro x y
    change 1 * 0 * _ - stress (layer T β r c) x i 1 =
      1 * 0 * _ - stress (layer T β r c) y i 1
    simp only [stress_eq,mul_zero,zero_mul]
  · refine layer_divergence z _ h.e ?_ ?_
    · intro k x y he
      simp only [total_formula,thermal,kinetic,mass,traction,stress_eq]
      simp only [layer,temperature,he]
    intro x y
    rw [normal_total,normal_total]

theorem conduction (k : ℝ) (hk : β = k * r) (j : Axis) :
    (layer T β r c).q z j = k * (-dx j.succ (layer T β r c).θ z) := by
  change _ = k * (-dx j.succ (layer T r r c).θ z)
  rw [←fourier,hk]
  fin_cases j <;> simp [layer,mul_assoc,Contact.last3]

def boundary (T β c : ℝ) : Contact.Trace :=
  ⟨1, ![c,0,0], T, sigma β, ![0,β*c,0]⟩

def face (T β : ℝ) : Contact.Face :=
  ⟨![0,1,0],0,boundary T β 0,boundary T β 1,1,0,β,0⟩

theorem trace_eq (hz : z 2 = 0) :
    Seam.state (layer T β r c) z = boundary T β c := by
  rw [Seam.state,stress_eq]
  simp [layer,temperature,hz,boundary]

theorem law (hβ : 0 ≤ β) : Contact.Law (face T β) := by
  constructor <;> (try intro i; fin_cases i)
  all_goals norm_num [face,boundary,sigma,Contact.momentum,Contact.energy,Contact.mass,
    Contact.traction,Contact.storage,Contact.rim,Contact.stretch,dot,
    Fin.sum_univ_three,Contact.last3,hβ]

theorem slip_eq : Contact.slip (face T β) = β := by
  simp [Contact.slip,face,boundary,Fin.sum_univ_three,Contact.last3]

theorem observed : Contact.observed (face T β) = Contact.observed (face T 0) := by
  norm_num [Contact.observed,face,boundary,sigma,Contact.energy,Contact.mass,
    Contact.traction,dot,Fin.sum_univ_three,Contact.last3]

/-- The energy jump is the slip heat β. Bulk viscous heating is
separate and has density β on each side. -/
theorem junction (hβ : 0 ≤ β) (hz : z 2 = 0) :
    Seam.Joint (layer T β r 0) (layer T β r 1) z ![0,1,0] 0 0 0 β := by
  have hn : (0:ℝ) = dot (face T β).n (face T β).w := by simp [dot,face]
  have a := Seam.Joint.surface (f := face T β) (ν := ![0,1,0])
    (trace_eq T β r 0 z hz) (trace_eq T β r 1 z hz) rfl hn (law T β hβ)
  rw [slip_eq] at a
  exact a

/-- Both layer equations and their interface law hold with unit conductivity.
The statement concerns the stationary shear family, with temperature
positive near the plane whenever T is positive. -/
theorem unit_pair (hβ : 0 ≤ β) :
    (∀ x c, Equations (layer T β β c) x 0 0 ∧
      ∀ j : Axis, (layer T β β c).q x j = -dx j.succ (layer T β β c).θ x) ∧
    (∀ x : X, x 2 = 0 →
      Seam.Joint (layer T β β 0) (layer T β β 1) x ![0,1,0] 0 0 0 β) ∧
    Contact.Law (face T β) ∧ Contact.observed (face T β) = Contact.observed (face T 0) ∧
    Contact.source (face T β) = β :=
  ⟨fun x a => ⟨equations T β β a x hβ,fourier T β a x⟩,
    fun x hx => junction T β β x hβ hx,law T β hβ,observed T β,
    (Contact.balance (law T β hβ)).1.trans (slip_eq T β)⟩

theorem positive_near (hT : 0 < T) (hz : z 2 = 0) :
    ∀ᶠ x in nhds z, 0 < (layer T β r c).θ x := by
  have h : 0 < temperature T r c z := by simpa [temperature,hz] using hT
  exact (temp_diff T r c z).continuousAt.eventually (lt_mem_nhds h)

theorem positive_slab {L : ℝ} (hT : 3*L < 2*T) (hr : 0 ≤ r) (hL : r ≤ L)
    (hz : |z 2| ≤ 1) (hc : c = 0 ∨ c = 1) : 0 < (layer T β r c).θ z := by
  obtain ⟨a,b⟩ := abs_le.mp hz
  have h : 0 ≤ (1-z 2)*(z 2+1) :=
    mul_nonneg (sub_nonneg.mpr b) (by linarith only [a])
  have e : (z 2)^2 / 2 + c*z 2 ≤ 3/2 := by rcases hc with rfl|rfl <;> linarith only [h,b]
  change 0 < T - r * ((z 2)^2 / 2 + c*z 2)
  linarith only [mul_le_mul_of_nonneg_left e hr,hL,hT]

/-- A conductor is tested throughout the strip, including the trace. -/
def Conductor (b : Body) (k : ℝ) : Prop :=
  0 ≤ k ∧ ∀ x : X, |x 2| ≤ 1 → Equations b x 0 0 ∧
    0 < b.θ x ∧ b.e x = b.θ x ∧ ∀ j : Axis, b.q x j = k * (-dx j.succ b.θ x)

structure Experiment where
  L : Body
  R : Body
  k : ℝ
  f : Contact.Face

structure Admissible (e : Experiment) : Prop where
  left : Conductor e.L e.k
  right : Conductor e.R e.k
  normal : e.f.n = ![0,1,0]
  stationary : e.f.w = 0
  matching : ∀ x : X, x 2 = 0 → Seam.state e.L x = e.f.L ∧ Seam.state e.R x = e.f.R
  contact : Contact.Law e.f

/-- All primitive fields, deformation, and the full normal energy current
are known on both layers. The shear stress, conductive current and
transport coefficients are not measured independently. -/
abbrev Profile := Scalar × Scalar × Scalar × Scalar × (X → Vec) × (X → Mat) × Scalar
def profile (b : Body) : Profile := (b.ρ,b.p,b.θ,b.e,b.v,b.F,total b 2)
abbrev Observation := Profile × Profile × Contact.Observation
def readout (e : Experiment) : Observation :=
  (profile e.L,profile e.R,Contact.observed e.f)

/-- When conductivity is unknown too, take it equal to viscosity and
resistance. The temperatures are then identical for all β. -/
def sample (β : ℝ) : Experiment :=
  ⟨layer 2 β 1 0,layer 2 β 1 1,β,face 2 β⟩

theorem conductor (hβ : 0 ≤ β) (hc : c = 0 ∨ c = 1) :
    Conductor (layer 2 β 1 c) β := by
  refine ⟨hβ, fun x hx => ⟨equations 2 β 1 c x hβ,?_,rfl,?_⟩⟩
  · exact positive_slab 2 β 1 c x (L := 1) (by norm_num) zero_le_one le_rfl hx hc
  exact conduction 2 β 1 c x β (mul_one _).symm

theorem valid (hβ : 0 ≤ β) : Admissible (sample β) :=
  ⟨conductor β 0 hβ (Or.inl rfl),conductor β 1 hβ (Or.inr rfl),rfl,rfl,
    fun x hx => ⟨trace_eq 2 β 1 0 x hx,trace_eq 2 β 1 1 x hx⟩,law 2 β hβ⟩

theorem same_profile :
    profile (layer T β r c) = profile (layer T 0 r c) := by
  have a (b : ℝ) : total (layer T b r c) 2 = (fun _ => 0) := funext (normal_total T b r c)
  rw [profile,profile,a,a]
  rfl

theorem same : readout (sample β) = readout (sample 0) := by
  simp only [readout,sample,same_profile,observed]

theorem output : Contact.source (sample β).f = β := by
  simp [sample,Contact.source,face,boundary,dot,Fin.sum_univ_three,Contact.last3]

theorem source_coefficient {e : Experiment} (h : Admissible e)
    (he : readout e = readout (sample 0)) : Contact.source e.f = e.f.β := by
  have hobs : Contact.observed e.f = Contact.observed (sample 0).f :=
    congrArg (fun a : Observation => a.2.2) he
  have a : Contact.speedSq (sample 0).f = 1 := by
    simp [Contact.speedSq,sample,face,boundary,Fin.sum_univ_three,Contact.last3]
  rw [(Contact.balance h.contact).1]
  change e.f.β * Contact.speedSq e.f = _
  rw [Contact.same_speed hobs,a,mul_one]

variable {l u : ℝ}

/-- The range is exact over PDE solutions with the given observations. -/
theorem attainable (hl : 0 ≤ l) (q : ℝ) :
    (∃ e : Experiment, Admissible e ∧ readout e = readout (sample 0) ∧
      l ≤ e.f.β ∧ e.f.β ≤ u ∧ Contact.source e.f = q) ↔ l ≤ q ∧ q ≤ u := by
  constructor
  · rintro ⟨e,h,he,ha,hb,rfl⟩
    rw [source_coefficient h he]
    exact ⟨ha,hb⟩
  rintro ⟨ha,hb⟩
  exact ⟨sample q,valid q (hl.trans ha),same q,ha,hb,output q⟩

theorem minimax (hl : 0 ≤ l) (hu : l ≤ u) (a R : ℝ) :
    (∀ e : Experiment, Admissible e → readout e = readout (sample 0) →
      l ≤ e.f.β → e.f.β ≤ u → |Contact.source e.f - a| ≤ R) ↔
      |(l+u)/2 - a| + (u-l)/2 ≤ R := by
  rw [←le_sub_iff_add_le,abs_le]
  constructor
  · intro h
    have low := (abs_le.mp (h _ (valid l hl) (same l) le_rfl hu)).1
    have high := (abs_le.mp (h _ (valid u (hl.trans hu)) (same u) hu le_rfl)).2
    rw [output] at low high
    constructor <;> linarith only [low,high]
  rintro ⟨low,high⟩ e h he ha hb
  rw [source_coefficient h he,abs_le]
  constructor <;> linarith only [low,high,ha,hb]

/-- Keeping the strip and all measured fields fixed, every positive heat
is produced by a positive-conductivity solution. -/
theorem no_finite_bound (estimate radius : Observation → ℝ) :
    ∃ e : Experiment, Admissible e ∧ 0 < e.k ∧ readout e = readout (sample 1) ∧
      radius (readout e) < |Contact.source e.f - estimate (readout e)| := by
  let x := readout (sample 0)
  let b := |estimate x| + |radius x| + 1
  have hb : 0 < b := by
    dsimp [b]
    linarith only [abs_nonneg (estimate x),abs_nonneg (radius x)]
  refine ⟨sample b,valid b hb.le,hb,(same b).trans (same 1).symm,?_⟩
  rw [same,output]
  change radius x < |b - estimate x|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  dsimp [b]
  linarith only [le_abs_self (estimate x),le_abs_self (radius x)]

/-- The unit-conductivity family uses only the interface instruments.
A sufficiently high common interface temperature works throughout the
same strip for all coefficients in the prescribed interval. -/
def unitSample (T β : ℝ) : Experiment :=
  ⟨layer T β β 0,layer T β β 1,1,face T β⟩

theorem unit_valid (hβ : 0 ≤ β) (hT : 3*β < 2*T) : Admissible (unitSample T β) := by
  have h (a : ℝ) (ha : a = 0 ∨ a = 1) : Conductor (layer T β β a) 1 :=
    ⟨zero_le_one,fun x hx => ⟨equations T β β a x hβ,
      positive_slab T β β a x hT hβ le_rfl hx ha,rfl,
      conduction T β β a x 1 (one_mul _).symm⟩⟩
  exact ⟨h 0 (Or.inl rfl),h 1 (Or.inr rfl),rfl,rfl,
    fun x hx => ⟨trace_eq T β β 0 x hx,trace_eq T β β 1 x hx⟩,law T β hβ⟩

theorem fixed_conductivity (hl : 0 ≤ l) (hu : l ≤ u) (hT : 3*u < 2*T) (a R : ℝ) :
    (∀ e : Experiment, Admissible e → e.k = 1 →
      Contact.observed e.f = Contact.observed (face T 0) →
      l ≤ e.f.β → e.f.β ≤ u → |Contact.source e.f - a| ≤ R) ↔
      |(l+u)/2 - a| + (u-l)/2 ≤ R := by
  constructor
  · intro h
    have low := (abs_le.mp (h _ (unit_valid T l hl (by linarith only [hu,hT])) rfl
      (observed T l) le_rfl hu)).1
    have high := (abs_le.mp (h _ (unit_valid T u (hl.trans hu) hT) rfl
      (observed T u) hu le_rfl)).2
    simp only [unitSample,(unit_pair T l hl).2.2.2.2,(unit_pair T u (hl.trans hu)).2.2.2.2]
      at low high
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [low,high]
  intro h e he _ ho ha hb
  refine (Contact.minimax (law T 0 le_rfl) hl hu a R).mpr ?_ e.f he.contact ho ha hb
  have a₁ : Contact.speedSq (face T 0) = 1 := by
    simp [Contact.speedSq,face,boundary,Fin.sum_univ_three,Contact.last3]
  simpa only [a₁,mul_one] using h

end Kasumi.Coupled.Sliding
#print axioms Kasumi.Coupled.Sliding.velocity
#print axioms Kasumi.Coupled.Sliding.gradient
#print axioms Kasumi.Coupled.Sliding.stress_eq
#print axioms Kasumi.Coupled.Sliding.viscous_rate
#print axioms Kasumi.Coupled.Sliding.temp_diff
#print axioms Kasumi.Coupled.Sliding.fourier
#print axioms Kasumi.Coupled.Sliding.regular
#print axioms Kasumi.Coupled.Sliding.layer_divergence
#print axioms Kasumi.Coupled.Sliding.normal_total
#print axioms Kasumi.Coupled.Sliding.advected
#print axioms Kasumi.Coupled.Sliding.equations
#print axioms Kasumi.Coupled.Sliding.conduction
#print axioms Kasumi.Coupled.Sliding.trace_eq
#print axioms Kasumi.Coupled.Sliding.law
#print axioms Kasumi.Coupled.Sliding.slip_eq
#print axioms Kasumi.Coupled.Sliding.observed
#print axioms Kasumi.Coupled.Sliding.junction
#print axioms Kasumi.Coupled.Sliding.unit_pair
#print axioms Kasumi.Coupled.Sliding.positive_near
#print axioms Kasumi.Coupled.Sliding.positive_slab
#print axioms Kasumi.Coupled.Sliding.conductor
#print axioms Kasumi.Coupled.Sliding.valid
#print axioms Kasumi.Coupled.Sliding.same_profile
#print axioms Kasumi.Coupled.Sliding.same
#print axioms Kasumi.Coupled.Sliding.output
#print axioms Kasumi.Coupled.Sliding.source_coefficient
#print axioms Kasumi.Coupled.Sliding.attainable
#print axioms Kasumi.Coupled.Sliding.minimax
#print axioms Kasumi.Coupled.Sliding.no_finite_bound
#print axioms Kasumi.Coupled.Sliding.unit_valid
#print axioms Kasumi.Coupled.Sliding.fixed_conductivity
