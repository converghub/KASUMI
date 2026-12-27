import PhaseTransfer
import FiveBounds
import Mathlib.Tactic.FinCases

/-! Three-dimensional fluid and rigid-body contact at a fixed lever arm.
The rotational inertia is isotropic. A prescribed discrete gradient of
interfacial area carries capillary work. The contact impulse is obtained
in closed form including rotational feedback and midpoint drag. -/
noncomputable section
namespace Kasumi.RigidInterface
open Finset PhaseTransfer

abbrev V := Fin 3 → ℝ

def dot (x y : V) := ∑ a, x a * y a
def cross (x y : V) : V :=
  fun a => if a=0 then x 1*y 2-x 2*y 1 else if a=1 then x 2*y 0-x 0*y 2 else x 0*y 1-x 1*y 0

theorem positive (x : V) : 0 ≤ dot x x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem triple (r f : V) :
    cross (cross r f) r = dot r r • f - dot r f • r := by
  funext a
  fin_cases a <;> simp [cross,dot,Fin.sum_univ_three] <;> ring

theorem expand (p f : V) (z : ℝ) :
    z*kin (p+f) - z*kin p = dot (z • p) f + z * dot f f / 2 := by
  simp [kin,dot,Fin.sum_univ_three]
  ring

theorem contract (p f : V) (z : ℝ) :
    z*kin (p-f) - z*kin p = -dot (z • p) f + z * dot f f / 2 := by
  simp [kin,dot,Fin.sum_univ_three]
  ring

theorem dual (x y z : V) :
    dot x (cross y z) = dot (cross x y) z := by
  simp [cross,dot,Fin.sum_univ_three]
  ring

def slip (l m i : ℝ) (r p q j : V) := l • p - m • q - cross (i • j) r
def midpoint (l m i : ℝ) (r p q j f : V) :=
  (2:ℝ)⁻¹ • (slip l m i r p q j + slip l m i r (p-f) (q+f) (j+cross r f))
def energyK (l m i : ℝ) (p q j : V) := l*kin p + m*kin q + i*kin j

variable (l m i : ℝ) (r p q j f : V)
theorem momentum : p-f+(q+f)=p+q := by abel

theorem angular (x : V) :
    cross (x+r) (p-f) + cross x (q+f) + (j+cross r f) =
    cross (x+r) p + cross x q + j := by
  funext a
  fin_cases a <;> simp [cross] <;> ring

theorem response :
    midpoint l m i r p q j f =
    slip l m i r p q j - ((l+m+i*dot r r)/2) • f + (i*dot r f/2) • r := by
  funext a
  fin_cases a <;> simp [slip,midpoint,cross,dot,Fin.sum_univ_three] <;> ring

theorem dot_sub (a b c : V) : dot (a-b) c = dot a c - dot b c := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem dot_add (a b c : V) : dot (a+b) c = dot a c + dot b c := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_smul (x : ℝ) (a b : V) : dot (x • a) b = x*dot a b := by
  simp [dot,mul_sum,mul_assoc]

theorem comm (x y : V) : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl fun a _ => mul_comm _ _

theorem work :
    energyK l m i p q j - energyK l m i (p-f) (q+f) (j+cross r f) =
      dot (midpoint l m i r p q j f) f := by
  have he := expand j (cross r f) i
  rw [dual] at he
  have h : dot (cross r f) (cross r f) = dot r r*dot f f-dot r f*dot r f := by
    rw [dual,triple,dot_sub,dot_smul,dot_smul]
  rw [h] at he
  rw [response,dot_add,dot_sub,dot_smul,dot_smul,slip,dot_sub,dot_sub]
  unfold energyK
  linarith only [he,expand q f m,contract p f l]

/-- h is the force predictor (drag times pre-contact slip plus capillarity);
k and u are the diagonal and rank-one coefficients of the implicit law. -/
def inverse (k u : ℝ) (r h : V) : V :=
  (k+u*dot r r)⁻¹ • (h + (u*(dot r h/k)) • r)

theorem inverse_eq {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (r h : V) :
    let g := inverse k u r h
    (k+u*dot r r) • g - (u*dot r g) • r = h := by
  intro g
  have kd := add_pos_of_pos_of_nonneg hk (mul_nonneg hu (positive r))
  have hdot : dot r g = dot r h/k := by
    rw [comm r g]
    dsimp only [g,inverse]
    rw [dot_smul,dot_add,dot_smul,comm h r]
    field_simp
    ring
  rw [hdot]
  dsimp only [g,inverse]
  rw [smul_smul,mul_inv_cancel₀ kd.ne',one_smul,add_sub_cancel_right]

theorem injective {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (r f g : V)
    (he : (k+u*dot r r) • f - (u*dot r f) • r =
          (k+u*dot r r) • g - (u*dot r g) • r) : f = g := by
  have kd := add_pos_of_pos_of_nonneg hk (mul_nonneg hu (positive r))
  have hp := congrArg (fun s => dot s r) he
  simp only [dot_sub,dot_smul,comm f r,comm g r] at hp
  have hd : dot r f = dot r g := by
    apply mul_left_cancel₀ hk.ne'
    linarith only [hp]
  rw [hd] at he
  have ha := sub_left_inj.mp he
  funext a
  exact mul_left_cancel₀ kd.ne' (congrFun ha a)

/-- Body inverse mass and inverse isotropic inertia are m and i.
The area gradient b is frozen in this local constitutive event.
k is the drag coefficient integrated over the time step t. -/
structure Body where
  m : ℝ
  i : ℝ
  q : V
  j : V
  r : V
  b : V
  σ : ℝ
  k : ℝ
  t : ℝ
  area : ℝ
  mass_pos : 0 < m
  inertia_pos : 0 < i
  tension : 0 ≤ σ
  drag : 0 ≤ k
  step : 0 < t
  initial : 0 ≤ area

variable (b : Body)
def diag := 1+b.k*(l+b.m)/2
def rankOne := b.k*b.i/2
def cap := (b.t*b.σ) • b.b
def load := b.k • slip l b.m b.i b.r p b.q b.j + cap b
def impulse := inverse (diag l b) (rankOne b) b.r (load l p b)
def mid := midpoint l b.m b.i b.r p b.q b.j (impulse l p b)
def dissip := b.k*dot (mid l p b) (mid l p b)
def areaNext := b.area+b.t*dot b.b (mid l p b)
def bodyK (b : Body) (q j : V) := b.m*kin q+b.i*kin j
def oldBody := bodyK b b.q b.j
def newBody := bodyK b (b.q+impulse l p b) (b.j+cross b.r (impulse l p b))

theorem diag_pos (hl : 0 < l) : 0 < diag l b := by
  have hm := b.mass_pos
  have hk := b.drag
  unfold diag
  positivity

theorem rank_nonneg : 0 ≤ rankOne b :=
  div_nonneg (mul_nonneg b.drag b.inertia_pos.le) (by norm_num)

theorem law_iff :
    f = b.k • midpoint l b.m b.i b.r p b.q b.j f + cap b ↔
    (diag l b + rankOne b * dot b.r b.r) • f - (rankOne b * dot b.r f) • b.r = load l p b := by
  rw [response,funext_iff,funext_iff]
  apply forall_congr'
  intro a
  simp only [load,diag,rankOne,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> intro h <;> linarith only [h]

theorem constitutive (hl : 0 < l) :
    impulse l p b = b.k • mid l p b + cap b := by
  exact (law_iff l p (impulse l p b) b).mpr
    (inverse_eq (diag_pos l b hl) (rank_nonneg b) _ _)

theorem unique (hl : 0 < l) (h : f = b.k • midpoint l b.m b.i b.r p b.q b.j f + cap b) :
    f = impulse l p b := by
  have hf := (law_iff l p f b).mp h
  exact injective (diag_pos l b hl) (rank_nonneg b) _ _ _
    (hf.trans (inverse_eq (diag_pos l b hl) (rank_nonneg b) _ _).symm)

theorem dissip_nonneg : 0 ≤ dissip l p b := mul_nonneg b.drag (positive _)

theorem partition_work (hl : 0 < l) :
    dot (mid l p b) (impulse l p b) =
      dissip l p b + b.σ*(areaNext l p b-b.area) := by
  have hc := congrArg (fun f => dot f (mid l p b)) (constitutive l p b hl)
  rw [comm]
  dsimp only at hc
  rw [dot_add,dot_smul,cap,dot_smul] at hc
  rw [hc,dissip,areaNext]
  ring

theorem conserve (hl : 0 < l) :
    l*kin p + oldBody b + b.σ*b.area =
      l*kin (p-impulse l p b) + newBody l p b + b.σ*areaNext l p b + dissip l p b := by
  have hw := work l b.m b.i b.r p b.q b.j (impulse l p b)
  have hp := partition_work l p b hl
  unfold mid at hp
  unfold energyK at hw
  unfold newBody oldBody bodyK
  linarith only [hw,hp]

/-- If the linear area law violates positivity, it must be rejected.
For nonzero stiffness this is equivalent to an available-work check. -/
theorem area_guard (hl : 0 < l) (hh : 0 < b.σ) :
    0 ≤ areaNext l p b ↔ l*kin (p-impulse l p b) + newBody l p b + dissip l p b ≤
      l*kin p + oldBody b + b.σ*b.area := by
  rw [conserve l p b hl]
  constructor
  · intro ha
    linarith only [mul_nonneg hh.le ha]
  intro ha
  apply nonneg_of_mul_nonneg_right _ hh
  linarith only [ha]

section Couple
variable {I : Type*} [Fintype I] (c : Cell I (Fin 3)) (a : I)
def invMass := (new c.mass a)⁻¹
def parcel := new c.mass a • mean c.mass c.velocity a
def touch := impulse (invMass c a) (parcel c a) b
def contact := dissip (invMass c a) (parcel c a) b
def finalArea := areaNext (invMass c a) (parcel c a) b
def finalBody := newBody (invMass c a) (parcel c a) b

variable (share : I → ℝ)
def supply (j : I) := share j * contact b c a
def heatGain := internalGain c (supply b c a share)
theorem split_heat (hc : Physical c) (hs : (∑ j, share j) = 1) :
    heatGain b c a share = loss c + contact b c a ∧ 0 ≤ heatGain b c a share := by
  have he : heatGain b c a share = loss c + contact b c a := by
    simp only [heatGain,gain c _ hc,supply,←sum_mul,hs,one_mul]
  exact ⟨he,he.symm ▸ add_nonneg (loss_nonneg c hc) (dissip_nonneg _ _ _)⟩

theorem kin_scale (x : ℝ) (v : V) : kin (x • v) = x^2 * kin v := by
  simp only [kin,mul_sum,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

theorem parcel_energy (hc : Physical c) : invMass c a * kin (parcel c a) = afterK c a := by
  have h := hc.newM a
  rw [invMass,parcel,kin_scale,afterK]
  field_simp
  ring

theorem mass_pos (hc : Physical c) : 0 < invMass c a := inv_pos.mpr (hc.newM a)

variable [DecidableEq I]
def postV (j : I) :=
  if j = a then invMass c a • (parcel c a-touch b c a)
  else mean c.mass c.velocity j
def postK (j : I) := new c.mass j * kin (postV b c a j)
def postE (j : I) := afterU c (supply b c a share) j + postK b c a j

theorem post_momentum (hc : Physical c) (j : I) (d : Fin 3) :
    new c.mass j * postV b c a j d =
    new c.mass j * mean c.mass c.velocity j d - (if j=a then touch b c a d else 0) := by
  by_cases h : j=a
  · subst j
    have hp := hc.newM a
    simp only [postV,ite_true,invMass,parcel,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
  simp [postV,h]

theorem total_momentum (hc : Physical c) (d : Fin 3) :
    (∑ j, new c.mass j * postV b c a j d) + (b.q+touch b c a) d =
    (∑ j, old c.mass j * c.velocity j d) + b.q d := by
  simp only [post_momentum b c a hc,sum_sub_distrib,PhaseTransfer.momentum _ _ hc.transfers,
    Pi.add_apply,sum_ite_eq',mem_univ,ite_true]
  ring

theorem post_kinetic (hc : Physical c) (j : I) :
    postK b c a j =
      afterK c j + (if j=a then invMass c a * kin (parcel c a-touch b c a)-afterK c a else 0) := by
  by_cases h : j=a
  · subst j
    simp only [postK,postV,ite_true,kin_scale,invMass]
    have hp := hc.newM a
    rw [add_sub_cancel]
    field_simp
    ring
  simp [postK,postV,h,afterK]

theorem total_energy (hc : Physical c) (hs : (∑ j, share j) = 1) :
    (∑ j, postE b c a share j) + finalBody b c a + b.σ*finalArea b c a =
    (∑ j, beforeE c j) + oldBody b + b.σ*b.area := by
  have hh := conserve (invMass c a) (parcel c a) b (mass_pos c a hc)
  rw [parcel_energy c a hc] at hh
  have he := PhaseTransfer.energy c (supply b c a share) hc
  have hn : (∑ j, supply b c a share j) = contact b c a := by
    simp only [supply,←sum_mul,hs,one_mul]
  rw [hn] at he
  simp only [afterE,sum_add_distrib] at he
  simp only [postE,post_kinetic b c a hc,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  unfold finalBody finalArea touch
  unfold contact at he
  linarith only [he,hh]

structure Valid : Prop where
  physical : Physical c
  normalize : (∑ j, share j) = 1
  weights : ∀ j, 0 ≤ share j
  thermal : accepts c (supply b c a share)
  area : 0 ≤ finalArea b c a

omit [DecidableEq I] in
theorem affordable (hs : ∀ j, 0 ≤ share j)
    (ht : accepts c (fun _ => 0)) : accepts c (supply b c a share) := by
  intro j
  have hj := ht j
  have hp : 0 ≤ supply b c a share j := mul_nonneg (hs j) (dissip_nonneg _ _ _)
  unfold source at hj ⊢
  simp only [add_zero] at hj
  exact add_pos_of_pos_of_nonneg hj hp

/-- Certified, positive finite event after conversion, contact, thermal
redistribution and capillary work. This does not specify a reaction rate. -/
theorem coupled (h : Valid b c a share) :
    (∀ j, 0 < new c.mass j ∧ 0 < new c.volume j ∧ 0 < afterT c (supply b c a share) j) ∧
    (∑ j, new c.mass j) = ∑ j, old c.mass j ∧
    (∑ j, new c.volume j) = 1 ∧
    (∀ d, (∑ j, new c.mass j * postV b c a j d) + (b.q+touch b c a) d =
      (∑ j, old c.mass j * c.velocity j d) + b.q d) ∧
    (∑ j, postE b c a share j) + finalBody b c a + b.σ*finalArea b c a =
      (∑ j, beforeE c j) + oldBody b + b.σ*b.area ∧
    heatGain b c a share = loss c + contact b c a ∧
    0 ≤ heatGain b c a share ∧ 0 ≤ finalArea b c a := by
  have hc := h.physical
  have ha := split_heat b c a share hc h.normalize
  exact ⟨fun j => ⟨hc.newM j,hc.newV j,(thermal_guard c _ hc).mp h.thermal j⟩,total_mass _,
    (fractions c hc).1,total_momentum b c a hc,total_energy b c a share hc h.normalize,
    ha.1,ha.2,h.area⟩

end Couple

section Budget
open FiveTerms FiveBounds HeatBox

/-- One event on each of the continuum, semi-discrete, implicit, and
stopped paths. Compatibility of the event inputs with each path is
external to this accounting statement. -/
structure Event (I : Type*) [Fintype I] where
  b : Body
  c : Cell I (Fin 3)
  a : I
  share : I → ℝ
  valid : Valid b c a share

variable {I : Type*} [Fintype I]
def amount (e : Event I) := heatGain e.b e.c e.a e.share
def release (e : Event I) := loss e.c + contact e.b e.c e.a

theorem budget (e : Event I) : amount e = release e ∧ 0 ≤ amount e :=
  split_heat _ _ _ _ e.valid.physical e.valid.normalize

def append (p : Split) (w x y z : Event I) : Split :=
  ⟨p.shock,p.friction+release w,p.space+(amount x-amount w),
    p.time+(amount y-amount x),p.iteration+(amount z-amount y)⟩

theorem joined (p : Split) (w x y z : Event I) (hf : 0 ≤ p.friction) :
    (append p w x y z).sum = p.sum + amount z ∧
    0 ≤ (append p w x y z).friction := by
  simp only [append,Split.sum,←(budget w).1]
  exact ⟨by ring,add_nonneg hf (budget w).2⟩

def plus (a b : Band) : Band := ⟨a.lo+b.lo,a.hi+b.hi⟩
def update (p : Box) (w x y z : Band) : Box :=
  ⟨p.shock,plus p.friction w,plus p.space (gap x w),plus p.time (gap y x),
    plus p.iteration (gap z y)⟩

theorem add_sound {a b : Band} {u v : ℝ} (ha : In a u) (hb : In b v) :
    In (plus a b) (u+v) :=
  ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem update_sound {p : Split} {u : Box} {w x y z : Event I} {W X Y Z : Band}
    (hp : Contains u p) (hw : In W (amount w)) (hx : In X (amount x))
    (hy : In Y (amount y)) (hz : In Z (amount z)) :
    Contains (update u W X Y Z) (append p w x y z) := by
  have hr := hw
  rw [(budget w).1] at hr
  exact ⟨hp.1,add_sound hp.2.1 hr,add_sound hp.2.2.1 (HeatBox.sub hx hw),
    add_sound hp.2.2.2.1 (HeatBox.sub hy hx),add_sound hp.2.2.2.2 (HeatBox.sub hz hy)⟩

end Budget

end Kasumi.RigidInterface
#print axioms Kasumi.RigidInterface.positive
#print axioms Kasumi.RigidInterface.triple
#print axioms Kasumi.RigidInterface.expand
#print axioms Kasumi.RigidInterface.contract
#print axioms Kasumi.RigidInterface.dual
#print axioms Kasumi.RigidInterface.momentum
#print axioms Kasumi.RigidInterface.angular
#print axioms Kasumi.RigidInterface.response
#print axioms Kasumi.RigidInterface.dot_sub
#print axioms Kasumi.RigidInterface.dot_add
#print axioms Kasumi.RigidInterface.dot_smul
#print axioms Kasumi.RigidInterface.comm
#print axioms Kasumi.RigidInterface.work
#print axioms Kasumi.RigidInterface.inverse_eq
#print axioms Kasumi.RigidInterface.injective
#print axioms Kasumi.RigidInterface.diag_pos
#print axioms Kasumi.RigidInterface.rank_nonneg
#print axioms Kasumi.RigidInterface.law_iff
#print axioms Kasumi.RigidInterface.constitutive
#print axioms Kasumi.RigidInterface.unique
#print axioms Kasumi.RigidInterface.dissip_nonneg
#print axioms Kasumi.RigidInterface.partition_work
#print axioms Kasumi.RigidInterface.conserve
#print axioms Kasumi.RigidInterface.area_guard
#print axioms Kasumi.RigidInterface.split_heat
#print axioms Kasumi.RigidInterface.kin_scale
#print axioms Kasumi.RigidInterface.parcel_energy
#print axioms Kasumi.RigidInterface.mass_pos
#print axioms Kasumi.RigidInterface.post_momentum
#print axioms Kasumi.RigidInterface.total_momentum
#print axioms Kasumi.RigidInterface.post_kinetic
#print axioms Kasumi.RigidInterface.total_energy
#print axioms Kasumi.RigidInterface.affordable
#print axioms Kasumi.RigidInterface.coupled
#print axioms Kasumi.RigidInterface.budget
#print axioms Kasumi.RigidInterface.joined
#print axioms Kasumi.RigidInterface.add_sound
#print axioms Kasumi.RigidInterface.update_sound
