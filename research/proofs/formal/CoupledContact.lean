import PhaseDrag
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A sharp material interface with constant surface tension. The normal
points from L to R. Both tractions use this same normal, positive for
tension. The tangential stress resists slip. Patch area expansion and
the work on its rim are both retained in the total energy balance. -/
noncomputable section
namespace Kasumi.Coupled.Contact
open PhaseAffine Finset

abbrev V := Fin 3 → ℝ

structure Trace where
  ρ : ℝ
  v : V
  e : ℝ
  σ : Fin 3 → V
  q : V

structure Face where
  n : V
  w : V
  L : Trace
  R : Trace
  γ : ℝ
  κ : ℝ
  β : ℝ
  tangentialDiv : ℝ

def traction (n : V) (a : Trace) : V := fun i => dot (a.σ i) n
def mass (n w : V) (a : Trace) := a.ρ * (dot n a.v - dot n w)
def momentum (n w : V) (a : Trace) (i : Fin 3) :=
  mass n w a * a.v i - traction n a i
def energy (n w : V) (a : Trace) :=
  mass n w a * (a.e + dot a.v a.v / 2) + dot n a.q - dot (traction n a) a.v

/-- Instantaneous area growth divided by area. Curvature is div_Γ n. -/
def stretch (f : Face) := f.tangentialDiv + f.κ * dot f.n f.w
def storage (f : Face) := f.γ * stretch f
def rim (f : Face) := f.γ * f.tangentialDiv

def source (f : Face) : ℝ := dot f.n f.R.q - dot f.n f.L.q
def slip (f : Face) : ℝ := f.β * ∑ i, (f.R.v i - f.L.v i)^2

/-- No phase change, surface mass, surface viscosity or surface heat
conduction. Internal specific energy e may include stored strain energy. -/
structure Law (f : Face) : Prop where
  unit : dot f.n f.n = 1
  densityL : 0 < f.L.ρ
  densityR : 0 < f.R.ρ
  tension : 0 ≤ f.γ
  friction : 0 ≤ f.β
  left : dot f.n f.L.v = dot f.n f.w
  right : dot f.n f.R.v = dot f.n f.w
  jump : ∀ i, momentum f.n f.w f.R i - momentum f.n f.w f.L i + f.γ*f.κ*f.n i = 0
  navier : ∀ i, traction f.n f.L i - dot (traction f.n f.L) f.n * f.n i =
    f.β * (f.R.v i - f.L.v i)
  total : energy f.n f.w f.R - energy f.n f.w f.L + storage f = rim f

variable {f : Face}

theorem impermeable (h : Law f) : mass f.n f.w f.L = 0 ∧ mass f.n f.w f.R = 0 := by
  simp [mass,h.left,h.right]

theorem traction_jump (h : Law f) (i : Fin 3) :
    traction f.n f.R i = traction f.n f.L i + f.γ*f.κ*f.n i := by
  have hj := h.jump i
  rw [momentum,momentum,(impermeable h).1,(impermeable h).2] at hj
  linarith only [hj]

theorem split_power (h : Law f) :
    dot (traction f.n f.R) f.R.v - dot (traction f.n f.L) f.L.v =
      slip f + (storage f - rim f) := by
  have h₁ : dot (traction f.n f.R) f.R.v =
      dot (traction f.n f.L) f.R.v + f.γ*f.κ*dot f.n f.R.v := by
    simp only [dot,traction_jump h,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  have h₂ :
      dot (traction f.n f.L) f.R.v - dot (traction f.n f.L) f.L.v -
        dot (traction f.n f.L) f.n * (dot f.n f.R.v - dot f.n f.L.v) = slip f := by
    unfold slip
    conv_lhs =>
      rw [dot,dot,dot,dot,dot,
          ←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hn := congrArg (fun x => x * (f.R.v i - f.L.v i)) (h.navier i)
    dsimp only [dot] at hn
    linarith only [hn]
  rw [h.left,h.right,sub_self,mul_zero,sub_zero] at h₂
  rw [h₁,h.right,storage,rim,stretch]
  linarith only [h₂]

theorem balance (h : Law f) : source f = slip f ∧ 0 ≤ slip f := by
  have ht := h.total
  rw [energy,energy,(impermeable h).1,(impermeable h).2,zero_mul,zero_mul] at ht
  constructor
  · unfold source
    linarith only [ht,split_power h]
  exact mul_nonneg h.friction (sum_nonneg fun i _ => sq_nonneg _)


theorem vanishes (h : Law f) : source f = 0 ↔ f.β = 0 ∨ f.R.v = f.L.v := by
  rw [(balance h).1,slip,mul_eq_zero,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [mem_univ,true_implies,sq_eq_zero_iff,sub_eq_zero,funext_iff]

def translate (a : Trace) (c : V) := {a with v := a.v + c}

/-- Translating by c adds no full surface dilation. Projecting a constant
velocity onto a curved tangent plane changes its tangential divergence. -/
def boost (f : Face) (c : V) : Face :=
  { f with
    w := f.w+c
    L := translate f.L c
    R := translate f.R c
    tangentialDiv := f.tangentialDiv - f.κ*dot f.n c }

theorem dot_add (n a b : V) : dot n (a+b) = dot n a + dot n b := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem boost_area (f : Face) (c : V) :
    storage (boost f c) = storage f ∧ rim (boost f c) = rim f - f.γ*f.κ*dot f.n c := by
  simp only [storage,rim,boost,stretch,dot_add]
  constructor <;> ring

theorem boost_mass (n w c : V) (a : Trace) :
    mass n (w+c) (translate a c) = mass n w a := by
  simp only [mass,translate,dot_add,add_sub_add_right_eq_sub]

theorem boost_energy {n w : V} {a : Trace} (hm : mass n w a = 0) (c : V) :
    energy n (w+c) (translate a c) = energy n w a - dot (traction n a) c := by
  rw [energy,boost_mass,energy,hm,zero_mul,zero_mul]
  change 0 + dot n a.q - dot (traction n a) (a.v+c) = _
  rw [dot_add]
  ring

theorem boost_law (h : Law f) (c : V) : Law (boost f c) := by
  have h₁ (i) : traction (boost f c).n (boost f c).L i = traction f.n f.L i := rfl
  have h₂ (i) : traction (boost f c).n (boost f c).R i = traction f.n f.R i := rfl
  obtain ⟨mL,mR⟩ := impermeable h
  refine ⟨h.unit,h.densityL,h.densityR,h.tension,h.friction,?_,?_,?_,?_,?_⟩
  · simp only [boost,translate,dot_add,h.left]
  · simp only [boost,translate,dot_add,h.right]
  · intro i
    have a : mass (boost f c).n (boost f c).w (boost f c).L = 0 :=
      (boost_mass f.n f.w c f.L).trans mL
    have b : mass (boost f c).n (boost f c).w (boost f c).R = 0 :=
      (boost_mass f.n f.w c f.R).trans mR
    rw [momentum,momentum,a,b,h₁,h₂,traction_jump h]
    simp only [boost]
    ring
  · intro i
    simpa only [boost,translate,traction,Pi.add_apply,add_sub_add_right_eq_sub]
      using h.navier i
  have h₃ : dot (traction f.n f.R) c = dot (traction f.n f.L) c +
      f.γ*f.κ*dot f.n c := by
    simp only [dot,traction_jump h,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [(boost_area f c).1,(boost_area f c).2]
  simp only [boost,boost_energy mR,boost_energy mL,h₃]
  linarith only [h.total]

theorem invariant (h : Law f) (c : V) :
    Law (boost f c) ∧ source (boost f c) = source f ∧ slip (boost f c) = slip f :=
  ⟨boost_law h c,rfl, ((balance (boost_law h c)).1.symm.trans (balance h).1)⟩


open Filter Topology

/-- A material path on a regular level set has the prescribed normal
speed. The surface need not be a graph. The spatial gradient is g n. -/
theorem level_speed {Φ : ℝ × V → ℝ} {X : ℝ → V} {n w : V} {t a g : ℝ}
    {D : (ℝ × V) →L[ℝ] ℝ}
    (hd : HasFDerivAt Φ D (t,X t)) (hx : HasDerivAt X w t)
    (hs : ∀ᶠ s in 𝓝 t, Φ (s,X s) = 0)
    (hg : 0 < g) (hD : ∀ p, D p = a*p.1+g*dot n p.2) :
    dot n w = -a/g := by
  have ht : HasDerivAt (fun s => (s, X s)) (1,w) t := (hasDerivAt_id' _).prodMk hx
  have h := hd.comp_hasDerivAt t ht
  have he : D (1,w) = 0 := h.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hs)
  rw [hD] at he
  simp only [mul_one] at he
  rw [eq_div_iff hg.ne']
  linarith only [he]


/-- G i j denotes the derivative of component i along axis j. -/
def surfaceDiv (n : V) (G : Fin 3 → V) := ∑ i, (G i i - n i * dot (G i) n)

def tangentGradient (n w h : V) (G B : Fin 3 → V) : Fin 3 → V :=
  fun i j => G i j - (h j*n i + dot n w*B i j)

/-- Along a line in direction j, differentiate W - (N·W)N. Here h j
is the derivative of normal speed, B i j that of the normal. -/
theorem tangent_deriv {N W : ℝ → V} {t : ℝ} {h : V} {G B : Fin 3 → V}
    (i j : Fin 3) (hw : HasDerivAt (fun s => W s i) (G i j) t)
    (hn : HasDerivAt (fun s => N s i) (B i j) t)
    (ha : HasDerivAt (fun s => dot (N s) (W s)) (h j) t) :
    HasDerivAt (fun s => W s i - dot (N s) (W s) * N s i)
      (tangentGradient (N t) (W t) h G B i j) t :=
  hw.sub (ha.mul hn)

theorem area_formula (n w h : V) (G B : Fin 3 → V) (hn : dot n n = 1) :
    surfaceDiv n G = surfaceDiv n (tangentGradient n w h G B) +
      surfaceDiv n B * dot n w := by
  have h₁ := congrArg (fun a => a * dot h n) hn
  simp only [surfaceDiv,dot,tangentGradient,Fin.sum_univ_three] at h₁ ⊢
  linarith only [h₁]


/-- Local traces at a curved material interface. Unit normal speed,
unit relative sliding, curvature two, isotropic compression plus shear.
The free coefficient b is the tangential resistance. -/
def specimen (b : ℝ) : Face :=
  { n := ![1,0,0]
    w := ![1,0,0]
    L := ⟨1, ![1,0,0], 1, ![![-3,b,0],![b,-3,0],![0,0,-3]], ![0,0,0]⟩
    R := ⟨2, ![1,1,0], 2, ![![-1,b,0],![b,-1,0],![0,0,-1]], ![b,0,0]⟩
    γ := 1
    κ := 2
    β := b
    tangentialDiv := 0 }

theorem last3 {α : Type} (a b c : α) : ![a,b,c] 2 = c := rfl

theorem specimen_law (b : ℝ) (hb : 0 ≤ b) : Law (specimen b) := by
  constructor <;> (try intro i; fin_cases i)
  all_goals norm_num [specimen,momentum,energy,mass,traction,storage,rim,stretch,
    dot,Fin.sum_univ_three,last3,hb]

theorem realize (b : ℝ) (hb : 0 ≤ b) (c : V) :
    ∃ f : Face, Law f ∧ source f = b ∧ slip f = b ∧ storage f = 2 ∧ f.w = c := by
  let u := c - (specimen b).w
  have hs : source (specimen b) = b := by simp [source,specimen,dot,Fin.sum_univ_three,last3]
  have h := boost_law (specimen_law b hb) u
  refine ⟨boost (specimen b) u,h,hs,(balance h).1.symm.trans hs,?_,?_⟩
  · rw [(boost_area _ _).1]
    norm_num [storage,stretch,specimen,dot,Fin.sum_univ_three,last3]
  simp only [boost,u,add_sub_cancel]

/-- Measurements omit the resistance, heat flux and shear traction.
Both total energy fluxes and both normal stresses are observed. -/
abbrev Reading := ℝ × ℝ × V × ℝ × ℝ
abbrev Observation := V × V × ℝ × ℝ × ℝ × Reading × Reading

def observed (f : Face) : Observation :=
  let side := fun (a : Trace) =>
    (a.ρ,a.e,a.v,dot (traction f.n a) f.n,energy f.n f.w a)
  (f.n,f.w,f.γ,f.κ,f.tangentialDiv,side f.L,side f.R)

theorem same_observed (b : ℝ) : observed (specimen b) = observed (specimen 0) := by
  norm_num [observed,specimen,energy,mass,traction,dot,Fin.sum_univ_three,last3]

/-- Failure of any finite error guarantee based on these data alone. -/
theorem obstruction (estimate radius : Observation → ℝ) :
    ∃ f : Face, Law f ∧ radius (observed f) < |source f - estimate (observed f)| := by
  let x := observed (specimen 0)
  let b := |estimate x| + |radius x| + 1
  have hb : 0 ≤ b := by
    dsimp [b]
    linarith only [abs_nonneg (estimate x),abs_nonneg (radius x)]
  have hs : source (specimen b) = b := by
    simp [source,specimen,dot,Fin.sum_univ_three,last3]
  refine ⟨specimen b,specimen_law b hb,?_⟩
  rw [hs,same_observed b]
  change radius x < |b - estimate x|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  dsimp [b]
  linarith only [le_abs_self (estimate x),le_abs_self (radius x)]


/-- Symmetric stress increment d⊗n + n⊗d, compensated in total
energy by changing q along n. Only the local interface laws constrain
these traces. A given bulk constitutive model can constrain them further. -/
def adjust (n d : V) (a : Trace) : Trace :=
  { a with
    σ := fun i j => a.σ i j + d i*n j + n i*d j
    q := fun i => a.q i + dot d a.v*n i }

def correction (f : Face) (b : ℝ) : V :=
  fun i => (b-f.β)*(f.R.v i-f.L.v i)

def replaceResistance (f : Face) (b : ℝ) : Face :=
  { f with
    L := adjust f.n (correction f b) f.L
    R := adjust f.n (correction f b) f.R
    β := b }

theorem correction_tangent (h : Law f) (b : ℝ) : dot (correction f b) f.n = 0 := by
  calc
    _ = (b-f.β)*(dot f.n f.R.v - dot f.n f.L.v) := by
      simp only [correction,dot,← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h.left,h.right,sub_self,mul_zero]

theorem adjust_traction {n d : V} (a : Trace) (hn : dot n n = 1) (hd : dot d n = 0)
    (i : Fin 3) : traction n (adjust n d a) i = traction n a i + d i := by
  have ht : traction n (adjust n d a) i =
      traction n a i + d i*dot n n + n i*dot d n := by
    simp only [traction,adjust,dot,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [ht,hn,hd,mul_one,mul_zero,add_zero]

theorem adjust_work {n d : V} (a : Trace) (hn : dot n n = 1) (hd : dot d n = 0)
    (u : V) : dot (traction n (adjust n d a)) u = dot (traction n a) u + dot d u := by
  simp only [dot,adjust_traction a hn hd,add_mul,sum_add_distrib]

theorem adjust_energy {n d : V} (a : Trace) (hn : dot n n = 1) (hd : dot d n = 0)
    (w : V) : energy n w (adjust n d a) = energy n w a := by
  have hq : dot n (adjust n d a).q = dot n a.q + dot d a.v*dot n n := by
    simp only [dot,adjust,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  change mass n w a * (a.e + dot a.v a.v / 2) + dot n (adjust n d a).q -
    dot (traction n (adjust n d a)) a.v = _
  rw [adjust_work a hn hd,hq,hn,energy]
  ring

theorem replace_observed (h : Law f) (b : ℝ) :
    observed (replaceResistance f b) = observed f := by
  have ht := correction_tangent h b
  simp only [observed,replaceResistance,adjust_work _ h.unit ht,adjust_energy _ h.unit ht,
    ht,add_zero]
  rfl

theorem replace_law (h : Law f) {b : ℝ} (hb : 0 ≤ b) : Law (replaceResistance f b) := by
  have ht := correction_tangent h b
  refine ⟨h.unit,h.densityL,h.densityR,h.tension,hb,h.left,h.right,?_,?_,?_⟩
  · intro i
    have hj := h.jump i
    simp only [replaceResistance,momentum,adjust_traction _ h.unit ht]
    simp only [momentum,mass,adjust] at hj ⊢
    linarith only [hj]
  · intro i
    simp only [replaceResistance,adjust_work _ h.unit ht,adjust_traction _ h.unit ht,ht,
      add_zero]
    change traction f.n f.L i + (b-f.β)*(f.R.v i-f.L.v i) -
      dot (traction f.n f.L) f.n * f.n i = b * (f.R.v i - f.L.v i)
    linarith only [h.navier i]
  simpa only [replaceResistance,adjust_energy _ h.unit ht,storage,rim,stretch] using h.total


def speedSq (f : Face) := ∑ i, (f.R.v i - f.L.v i)^2

theorem speed_nonneg (f : Face) : 0 ≤ speedSq f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem same_speed {g : Face} (he : observed g = observed f) : speedSq g = speedSq f := by
  simp only [observed,Prod.mk.injEq] at he
  obtain ⟨_,_,_,_,_,⟨_,_,hL,_⟩,_,_,hR,_⟩ := he
  rw [speedSq,speedSq,hL,hR]

variable {l u : ℝ}

/-- Full attainable interval conditional on the measurements, including
zero sliding. The witness f establishes feasibility of the observations.
Its coefficient need not lie in the new calibration interval. -/
theorem attainable (h : Law f) (hl : 0 ≤ l) (hu : l ≤ u) (q : ℝ) :
    (∃ g : Face, Law g ∧ observed g = observed f ∧ l ≤ g.β ∧ g.β ≤ u ∧ source g = q) ↔
      l * speedSq f ≤ q ∧ q ≤ u * speedSq f := by
  constructor
  · rintro ⟨g,hg,he,h₁,h₂,rfl⟩
    have hs : source g = g.β * speedSq g := (balance hg).1
    rw [hs,same_speed he]
    exact ⟨mul_le_mul_of_nonneg_right h₁ (speed_nonneg f),
      mul_le_mul_of_nonneg_right h₂ (speed_nonneg f)⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨b,hb,bu,hq⟩ : ∃ b, l ≤ b ∧ b ≤ u ∧ b * speedSq f = q := by
    rcases (speed_nonneg f).eq_or_lt with hz | hp
    · refine ⟨l,le_rfl,hu,?_⟩
      rw [← hz,mul_zero] at h₁ h₂ ⊢
      exact le_antisymm h₁ h₂
    exact ⟨q / speedSq f,(le_div_iff₀ hp).2 h₁,(div_le_iff₀ hp).2 h₂,
      div_mul_cancel₀ q hp.ne'⟩
  have hg := replace_law h (hl.trans hb)
  exact ⟨replaceResistance f b,hg,replace_observed h b,hb,bu,(balance hg).1.trans hq⟩

/-- The exact worst-case radius at any proposed estimate c is the
half-width plus the displacement of c from the midpoint. -/
theorem minimax (h : Law f) (hl : 0 ≤ l) (hu : l ≤ u) (c r : ℝ) :
    (∀ g : Face, Law g → observed g = observed f → l ≤ g.β → g.β ≤ u →
      |source g - c| ≤ r) ↔
    |(l+u)*speedSq f/2 - c| + (u-l)*speedSq f/2 ≤ r := by
  have hw := mul_le_mul_of_nonneg_right hu (speed_nonneg f)
  rw [← le_sub_iff_add_le,abs_le]
  constructor
  · intro bound
    obtain ⟨a,ha,ea,la,au,sa⟩ := (attainable h hl hu (l*speedSq f)).2 ⟨le_rfl,hw⟩
    obtain ⟨b,hb,eb,lb,bu,sb⟩ := (attainable h hl hu (u*speedSq f)).2 ⟨hw,le_rfl⟩
    have low := (abs_le.mp (bound a ha ea la au)).1
    have high := (abs_le.mp (bound b hb eb lb bu)).2
    rw [sa] at low
    rw [sb] at high
    constructor <;> linarith only [low,high]
  rintro ⟨low,high⟩ g hg he lg gu
  obtain ⟨a,b⟩ := (attainable h hl hu (source g)).1 ⟨g,hg,he,lg,gu,rfl⟩
  rw [abs_le]
  constructor <;> linarith only [low,high,a,b]

/-- At every nonzero sliding speed, dropping the resistance bound
allows any nonnegative source with identical observations. -/
theorem unrestricted (h : Law f) (hs : f.R.v ≠ f.L.v) {q : ℝ} (hq : 0 ≤ q) :
    ∃ g : Face, Law g ∧ observed g = observed f ∧ source g = q := by
  have hp : 0 < speedSq f := by
    refine (speed_nonneg f).lt_of_ne (fun hz => ?_)
    have z : source (replaceResistance f 1) = 0 := by
      rw [(balance (replace_law h zero_le_one)).1]
      change 1 * speedSq f = 0
      rw [one_mul,hz]
    rcases (vanishes (replace_law h zero_le_one)).mp z with hv | hv
    · exact one_ne_zero hv
    exact hs hv
  obtain ⟨g,hg,he,_,_,s⟩ := (attainable h le_rfl (div_nonneg hq hp.le) q).2
    ⟨by simpa using hq, (div_mul_cancel₀ q hp.ne').symm.le⟩
  exact ⟨g,hg,he,s⟩

end Kasumi.Coupled.Contact
#print axioms Kasumi.Coupled.Contact.impermeable
#print axioms Kasumi.Coupled.Contact.traction_jump
#print axioms Kasumi.Coupled.Contact.split_power
#print axioms Kasumi.Coupled.Contact.balance
#print axioms Kasumi.Coupled.Contact.vanishes
#print axioms Kasumi.Coupled.Contact.dot_add
#print axioms Kasumi.Coupled.Contact.boost_area
#print axioms Kasumi.Coupled.Contact.boost_mass
#print axioms Kasumi.Coupled.Contact.boost_energy
#print axioms Kasumi.Coupled.Contact.boost_law
#print axioms Kasumi.Coupled.Contact.invariant
#print axioms Kasumi.Coupled.Contact.level_speed
#print axioms Kasumi.Coupled.Contact.tangent_deriv
#print axioms Kasumi.Coupled.Contact.area_formula
#print axioms Kasumi.Coupled.Contact.last3
#print axioms Kasumi.Coupled.Contact.specimen_law
#print axioms Kasumi.Coupled.Contact.realize
#print axioms Kasumi.Coupled.Contact.same_observed
#print axioms Kasumi.Coupled.Contact.obstruction
#print axioms Kasumi.Coupled.Contact.correction_tangent
#print axioms Kasumi.Coupled.Contact.adjust_traction
#print axioms Kasumi.Coupled.Contact.adjust_work
#print axioms Kasumi.Coupled.Contact.adjust_energy
#print axioms Kasumi.Coupled.Contact.replace_observed
#print axioms Kasumi.Coupled.Contact.replace_law
#print axioms Kasumi.Coupled.Contact.speed_nonneg
#print axioms Kasumi.Coupled.Contact.same_speed
#print axioms Kasumi.Coupled.Contact.attainable
#print axioms Kasumi.Coupled.Contact.minimax
#print axioms Kasumi.Coupled.Contact.unrestricted
