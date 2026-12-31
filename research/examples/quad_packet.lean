import quad_solve
import quad_refine

/-! A finite rational packet for the three-dimensional field window and eight tested channels. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene

variable (f : Scene)

/-- Choose the field radius and reserve half the sum budget for the moments. -/
def change (U : ℚ) (j : ℕ) :=
  1 + ∑ i, |rationalGain 1 f.D f.R f.A U j i|

def heatRadius (U τ : ℚ) (j : ℕ) := τ/2 / f.change U j

def stateRadius (S τ : ℚ) (n : ℕ) :=
  Wave.limit n (Wave.modulus S f.A) (Wave.coarse S f.A) f.R τ

def precision (k d τ : ℚ) (n j : ℕ) :=
  let U := Refinement.upper k d
  min (Refinement.cap k d/8) (min (f.heatRadius U τ j) (f.stateRadius (f.scale U) τ n))

def design (k d τ : ℚ) (n j : ℕ) :=
  Refinement.value k d (f.precision k d τ n j)

def prediction (k d τ : ℚ) (n j : ℕ) := f.place (f.design k d τ n j)

def answer (k d τ : ℚ) (n j : ℕ) (e : Read) :=
  let q := f.prediction k d τ n j
  q.fast e (q.allocate (τ/2))

theorem change_pos (U : ℚ) (j : ℕ) : 0 < f.change U j :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem enough (k d τ : ℚ) (n j : ℕ) :
    let U := Refinement.upper k d
    let r := f.precision k d τ n j
    r ≤ Refinement.cap k d/8 ∧ r ≤ f.heatRadius U τ j ∧ r ≤ f.stateRadius (f.scale U) τ n :=
  ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

namespace Physical

variable {f : Scene} (h : Physical f) {k d τ U c : ℚ} {x δ : ℝ} {p : Active.Mixed}
include h

theorem precision_pos (k : ℚ) (hd : 1/2 < d) (ht : 0 < τ) (n j : ℕ) :
    0 < f.precision k d τ n j := by
  let s := f.scale (Refinement.upper k d)
  have a := Wave.jump_bounds s f.A 0
  exact lt_min (div_pos (Refinement.cap_pos k hd) (by norm_num))
    (lt_min (div_pos (Trial.half ht) (f.change_pos _ _))
      (Wave.limit_pos n ht (Wave.modulus_positive s f.A) (a.1.trans a.2) h.domain.size))

theorem design_spec (hk : 0 ≤ k) (hd : 1/2 < d) (ht : 0 < τ) (n j : ℕ) :
    let c := f.design k d τ n j
    let r := f.precision k d τ n j
    1 < c-r ∧ c+r ≤ Refinement.upper k d ∧ recover k d ≤ (c:ℝ) ∧ |recover k d-c| < (r:ℝ) :=
  Refinement.rate_interval hk hd (h.precision_pos k hd ht n j) (f.enough k d τ n j).1

theorem thermal {j : ℕ} (hx : 1 < x) (hz : x ≤ c) (hu : c ≤ U)
    (hp : Onset.Closed (wave x) f.M f.Y f.Z f.b f.a δ p)
    (he : |x-c| < (f.heatRadius U τ j:ℝ)) :
    Wave.ThermalGoal (Window.test f.R) ((τ/2:ℚ):ℝ) x c p (f.place c).trialField := by
  intro e
  have g := h.domain
  have hv := hx.trans_le hz
  have hl : 1 ≤ U :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa using hv.le.trans (Rat.cast_le.mpr hu))
  have hq := (Drive.canonical f.M f.Y f.Z g.left g.right hv).2
  have B := support_box f.Y f.Z (Rat.cast_nonneg.mpr g.size) g.support g.phase
  have t (i : Fin 8) :
      |p.eight (Window.test f.R) e i - (f.place c).trialField.eight (Window.test f.R) e i| ≤
        ((|rationalGain 1 f.D f.R f.A U j i|:ℚ):ℝ) * |x-c| := by
    have y := ledger_change f.M f.Y f.Z g.left g.right hx g.test B
      ⟨le_rfl,hz.trans (Rat.cast_le.mpr hu)⟩ ⟨hz,Rat.cast_le.mpr hu⟩ hp hq e e i
    rw [sub_self,abs_zero,add_zero] at y
    exact y.trans (mul_le_mul_of_nonneg_right
      ((rational_bound g.size hl g.test g.support g.phase j i).trans (Rat.cast_le.mpr
        (le_abs_self _))) (abs_nonneg _))
  have e₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)
  rw [← Finset.sum_mul,← Rat.cast_sum] at e₁
  rw [heatRadius,Rat.cast_div,lt_div_iff₀ (Rat.cast_pos.mpr (f.change_pos _ _))] at he
  rw [change,Rat.cast_add,Rat.cast_one,mul_comm,add_mul,one_mul] at he
  exact (add_le_add le_rfl e₁).trans_lt he

end Physical
end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene

variable {f : Scene} {k d τ ε c : ℚ} {x δ : ℝ} {p : Active.Mixed}

theorem admitted_compatible (g : f.admitted k d x p) : f.compatible k d 0 x (1/8) p :=
  ⟨g.1.1,g.1.2,by rw [g.2,sub_self,abs_zero,Rat.cast_zero]⟩

namespace Physical
variable (h : Physical f)
include h

theorem realization (hk : 0 ≤ k) (hd : 1/2 < d) :
    f.admitted k d (recover k d) (f.exact (recover k d)) := by
  have g := h.domain
  have hr := Refinement.root_spec hk hd
  exact (observed_iff _ _ _ g.left g.right g.lab (Rat.cast_nonneg.mpr hk)).mpr
    ⟨by simpa using (Rat.cast_lt (K:=ℝ)).mpr hd,rfl,Drive.canonical _ _ _ g.left g.right hr.1⟩

theorem possible (hk : 0 ≤ k) (hε : 0 ≤ ε) :
    (∃ x p, f.compatible k d ε x (1/8) p) ↔ 1/2 < d+ε := by
  constructor
  · rintro ⟨y,q,hx,hp,he⟩
    have g := h.domain
    rw [closed_signal _ _ _ g.left g.right g.lab hx hp] at he
    have h₁ := response_gt (Rat.cast_nonneg.mpr hk) hx
    have h₂ := (abs_le.mp he).2
    apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    linarith
  intro hd
  have z := h.realization hk hd
  exact ⟨_,_,z.1.1,z.1.2,by rw [z.2,Rat.cast_add,add_sub_cancel_left,
    abs_of_nonneg (Rat.cast_nonneg.mpr hε)]⟩

theorem unique_strength (hk : 0 ≤ k) (hd : 1/2 < d) (hp : f.compatible k d 0 x δ p) :
    x = recover k d := by
  have a := hp.2.2
  have g := h.domain
  rw [Rat.cast_zero,abs_nonpos_iff,sub_eq_zero,closed_signal _ _ _ g.left g.right
    g.lab hp.1 hp.2.1] at a
  have h₁ := Refinement.root_spec hk hd
  exact (strict (Rat.cast_nonneg.mpr hk)).injOn hp.1.le h₁.1.le (a.trans h₁.2.symm)

theorem simultaneous (hk : 0 ≤ k) (hd : 1/2 < d) (ht : 0 < τ) {n : ℕ}
    (hn : 0 < n) (j : ℕ) (hp : f.compatible k d 0 x δ p) :
    let c := f.design k d τ n j
    let r := f.precision k d τ n j
    let U := Refinement.upper k d
    let q := f.prediction k d τ n j
    Wave.Result 1 f.D f.R f.A (f.scale U) c r f.M f.Y f.Z f.b f.a x δ
      (Window.test f.R) f.region p j ∧
    Wave.ThermalGoal (Window.test f.R) ((τ/2:ℚ):ℝ) x c p q.trialField ∧
    (δ = 1/8 → Wave.AccuracyGoal f.region n f.M c r τ p q.trialField) := by
  intro c r U q
  obtain ⟨l,u,e,b⟩ := h.design_spec hk hd ht n j
  have z := h.unique_strength hk hd hp
  rw [← z] at e b
  have hr : 0 < r := h.precision_pos k hd ht n j
  have hc : 1 < c := by
    have w : 1 < c-r := l
    linarith
  have v := h.domain.combined (h.cover U) hc (u.trans (f.enclosure U)) b.le hp.1 hp.2.1 j
  have ha := f.enough k d τ n j
  have i : c ≤ U := (le_add_of_nonneg_right hr.le).trans u
  refine ⟨v,h.thermal (j:=j) hp.1 e i hp.2.1
    (b.trans_le (Rat.cast_le.mpr ha.2.1)),?_⟩
  intro hδ
  have w := Wave.jump_bounds (f.scale U) f.A c
  exact Wave.deliver hn ht (Wave.modulus_positive _ _) w.1 w.2
    h.domain.size hr.le ha.2.2 (by exact_mod_cast hc) (v.state hδ)

end Physical
end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

/-- The compact packet stores all eight centers and absolute error bars.
It can be checked without a reference flow. -/
structure Packet where
  center : ℚ
  radius : ℚ
  bits : Vector ℕ 3
  values : Vector ℚ 8
  bars : Vector ℚ 8
  deriving Repr

namespace Packet
variable (v : Packet)

def budget := v.radius + ∑ i, v.bars.get i

def Covers (R : ℚ) (x : ℝ) (p : Active.Mixed) (e : Read) :=
  |x-v.center| ≤ (v.radius:ℝ) ∧
  ∀ (a : Readouts) (i : Fin 8), |p.eight (Window.test R) a i - (v.values.get i:ℝ)| ≤
    (v.bars.get i:ℝ) + |reading a i - reading (observed e) i|

theorem norm {R : ℚ} {x : ℝ} {p : Active.Mixed} {e : Read} (h : v.Covers R x p e) :
    |x-v.center| + ∑ i, |p.eight (Window.test R) (observed e) i - (v.values.get i:ℝ)| ≤
      (v.budget:ℝ) := by
  rw [budget,Rat.cast_add,Rat.cast_sum]
  exact add_le_add h.1 (Finset.sum_le_sum fun i _ => by simpa using h.2 (observed e) i)

end Packet

namespace Trial
variable (q : Trial)

/-- Cache the bit vector and the three physical moments before forming the bars. -/
def packet (U r t : ℚ) (j : ℕ) (e : Read) : Packet :=
  let u := Allocation.vector q.factors t
  let v := Vector.ofFn (q.component u.get)
  let y := q.evaluate e v.get
  let b := fun i => |rationalGain q.B q.D q.R q.A U j i| * r + q.loss u.get i
  ⟨q.x,r,u,Vector.ofFn y,Vector.ofFn b⟩

theorem get_vector {α : Type*} {n : ℕ} (v : Fin n → α) : (Vector.ofFn v).get = v := by
  funext i
  exact Vector.getElem_ofFn (f:=v) i.isLt

theorem packet_values (U r t : ℚ) (j : ℕ) (e : Read) :
    (q.packet U r t j e).values.get = q.fast e (q.allocate t) := by
  simp only [packet,get_vector,show q.component = q.numerical from funext fun i =>
    funext (q.component_eq i)]
  rfl

theorem packet_bars (U r t : ℚ) (j : ℕ) (e : Read) (i : Fin 8) :
    (q.packet U r t j e).bars.get i =
      |rationalGain q.B q.D q.R q.A U j i| * r + q.loss (q.allocate t) i := by
  simp only [packet,get_vector]
  rfl

end Trial

namespace Scene

variable (f : Scene)

def report (k d τ : ℚ) (n j : ℕ) (e : Read) :=
  let r := f.precision k d τ n j
  let q := f.place (Refinement.value k d r)
  q.packet (Refinement.upper k d) r (τ/2) j e

theorem track_answer (k d τ : ℚ) (n j : ℕ) (e : Read) :
    (f.report k d τ n j e).values.get = f.answer k d τ n j e :=
  Trial.packet_values _ _ _ _ _ _

theorem budget (c U r t : ℚ) (j : ℕ) (e : Read) :
    ((f.place c).packet U r t j e).budget =
      f.change U j * r + (f.place c).summed ((f.place c).allocate t) := by
  simp only [Packet.budget,Trial.packet_bars,Finset.sum_add_distrib,
    ← Finset.sum_mul,change,add_mul,one_mul,add_assoc]
  rfl

end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene
namespace Physical
variable {f : Scene} (h : Physical f) {x δ : ℝ} {c r U t k d ε τ : ℚ} {p : Active.Mixed}
include h

theorem covers (hx : 1 < x) (hc : 1 < c) (hxU : x ≤ U) (hcU : c ≤ U)
    (he : |x-c| ≤ (r:ℝ)) (hp : Onset.Closed (wave x) f.M f.Y f.Z f.b f.a δ p)
    (t : ℚ) (j : ℕ) (e : Read) :
    ((f.place c).packet U r t j e).Covers f.R x p e := by
  refine ⟨he,?_⟩
  intro a i
  have g := h.domain
  have hv := (Rat.cast_lt (K:=ℝ)).mpr hc
  rw [Rat.cast_one] at hv
  have hl := lt_min hx hv
  have hu : 1 ≤ U := hc.le.trans hcU
  have hq := (Drive.canonical f.M f.Y f.Z g.left g.right hv).2
  have B := support_box f.Y f.Z (Rat.cast_nonneg.mpr g.size) g.support g.phase
  have hm := ledger_change f.M f.Y f.Z g.left g.right hl g.test B
    ⟨min_le_left _ _,hxU⟩ ⟨min_le_right _ _,Rat.cast_le.mpr hcU⟩ hp hq a (observed e) i
  have hw := ((rational_bound g.size hu g.test g.support g.phase j i).trans
    (Rat.cast_le.mpr (le_abs_self _)))
  have m := hm.trans (add_le_add (mul_le_mul hw he (abs_nonneg _)
    (Rat.cast_nonneg.mpr (abs_nonneg _))) le_rfl)
  let u := (f.place c).allocate t
  rw [Trial.packet_values,Trial.packet_bars,Rat.cast_add,Rat.cast_mul,add_right_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add m ((h.regular hc).individual e u i))

omit h in
theorem within (f : Scene) (k d : ℚ) (ht : 0 < τ) (n j : ℕ) (e : Read) :
    (f.report k d τ n j e).budget < τ := by
  let U := Refinement.upper k d
  let r := f.precision k d τ n j
  have b : r ≤ τ/2 / f.change U j := (f.enough k d τ n j).2.1
  have z := (le_div_iff₀ (f.change_pos U j)).mp b
  have g := (f.prediction k d τ n j).feasible (Trial.half ht)
  change ((f.prediction k d τ n j).packet U r (τ/2) j e).budget < _
  unfold prediction
  rw [f.budget]
  unfold prediction at g
  linarith only [z,g]

end Physical
end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene

variable (f : Scene)

def discounted (k d ε c τ : ℚ) (j : ℕ) (e : Read) :=
  let r := residualRadius k d ε c
  (f.place c).packet (c+r) r (f.tolerance k d ε c τ j) j e

namespace Physical
variable {f : Scene} (h : Physical f) {x δ : ℝ} {c r U k d ε τ : ℚ} {p : Active.Mixed}
include h

theorem nonnegative (hu : 1 < U) (j : ℕ) (i : Fin 8) :
    0 ≤ rationalGain 1 f.D f.R f.A U j i := by
  have hx : (1:ℝ) ≤ U := by exact_mod_cast hu.le
  have e : 0 ≤ expCap f.A j := Rat.cast_nonneg.mp
    ((Real.exp_pos _).le.trans (exp_cap f.A j))
  have ht : 0 ≤ trialHeat U := Rat.cast_nonneg.mp (by rw [heat_cast]; exact heat_nonneg hx)
  have hr := h.2.2.2
  have ha : 0 ≤ f.A := by unfold A; positivity
  have hd : 0 ≤ f.D := by unfold D; positivity
  have hv : 0 ≤ U-1 := sub_nonneg.mpr hu.le
  have hp : 0 ≤ (4*U^2-1)/6-1/2 := by nlinarith
  have hU : 0 < U := zero_lt_one.trans hu
  fin_cases i <;> simp only [rationalGain,estimate] <;> norm_num <;> positivity

theorem margin_eq (hc : 1 < c) (hr : 0 ≤ r) (τ : ℚ) (j : ℕ) :
    f.margin c r τ j = τ - f.change (c+r) j * r := by
  have hu : 1 < c+r := hc.trans_le (le_add_of_nonneg_right hr)
  simp only [margin,change,abs_of_nonneg (h.nonnegative hu j _),add_mul,one_mul,
    Finset.sum_mul]

theorem discounted_budget (hc : 1 < c) (hε : 0 ≤ ε) (j : ℕ)
    (ht : 0 < f.tolerance k d ε c τ j) (e : Read) :
    (f.discounted k d ε c τ j e).budget < τ := by
  let r := residualRadius k d ε c
  have hr : 0 ≤ r := by unfold r residualRadius; positivity
  have a := (f.place c).feasible ht
  rw [discounted,f.budget]
  have b : f.tolerance k d ε c τ j = τ - f.change (c+r) j * r := h.margin_eq hc hr τ j
  exact (lt_sub_iff_add_lt'.mp (a.trans_eq b))

theorem discounted_cover (hk : 0 ≤ k) (hc : 1 < c) (hp : f.compatible k d ε x δ p)
    (τ : ℚ) (j : ℕ) (e : Read) :
    (f.discounted k d ε c τ j e).Covers f.R x p e := by
  have a := (h.residual hk hc j hp).estimate
  have hr := Rat.cast_nonneg.mp ((abs_nonneg _).trans a)
  exact h.covers hp.1 hc (by rw [Rat.cast_add]; linarith [(abs_le.mp a).2])
    (le_add_of_nonneg_right hr) a hp.2.1 _ _ _

end Physical
end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene

variable (f : Scene)

/-- Try any proposed sequence, checking every accepted trial by residual.
For exact data the planned upper iterate is always a finite fallback. -/
def eligible (k d ε τ : ℚ) (n j : ℕ) (c : ℚ) : Bool :=
  decide (1 < c) && f.passes k d ε c τ n j

def accept (k d ε τ : ℚ) (n j : ℕ) (trials : List ℚ) :=
  trials.find? (f.eligible k d ε τ n j)

def adaptive (k d τ : ℚ) (n j : ℕ) (trials : List ℚ) (e : Read) :=
  match f.accept k d 0 τ n j trials with
  | some c => f.discounted k d 0 c τ j e
  | none => f.report k d τ n j e

def Certified (k d ε τ : ℚ) (n : ℕ) (e : Read) (v : Packet) :=
  1 < v.center ∧ v.budget < τ ∧
    ∀ x δ p, f.compatible k d ε x δ p →
      v.Covers f.R x p e ∧
      (δ = 1/8 → Wave.AccuracyGoal f.region n f.M v.center v.radius τ p
        (f.place v.center).trialField)

theorem valid_trial {k d ε τ c : ℚ} {n j : ℕ} {trials : List ℚ}
    (h : f.accept k d ε τ n j trials = some c) :
    c ∈ trials ∧ 1 < c ∧ f.passes k d ε c τ n j = true := by
  have a := List.find?_some h
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq] at a
  exact ⟨List.mem_of_find?_eq_some h,a⟩

namespace Physical

variable {f : Scene} (h : Physical f) {k d ε c τ : ℚ} {n j : ℕ}
include h

theorem planned (hk : 0 ≤ k) (hd : 1/2 < d) (ht : 0 < τ)
    (hn : 0 < n) (j : ℕ) (e : Read) :
    f.Certified k d 0 τ n e (f.report k d τ n j e) := by
  let c := f.design k d τ n j
  let r := f.precision k d τ n j
  let U := Refinement.upper k d
  have hr : 0 < r := h.precision_pos k hd ht n j
  have z := h.design_spec hk hd ht n j
  have a : 1 < c-r := z.1
  have b : c+r ≤ U := z.2.1
  have hc : 1 < c := by linarith
  have hu : c ≤ U := by linarith
  refine ⟨hc,within f k d ht n j e,?_⟩
  intro x δ p hp
  have hs := h.simultaneous hk hd ht hn j hp
  have g : x ≤ (c:ℝ) := (h.unique_strength hk hd hp).le.trans z.2.2.1
  exact ⟨h.covers hp.1 hc (g.trans (Rat.cast_le.mpr hu)) hu hs.1.estimate hp.2.1
    (τ/2) j e,hs.2.2⟩

theorem accepted (hk : 0 ≤ k) (hε : 0 ≤ ε) (ht : 0 < τ) (hn : 0 < n)
    (hc : 1 < c) (z : f.passes k d ε c τ n j = true) (e : Read) :
    f.Certified k d ε τ n e (f.discounted k d ε c τ j e) := by
  have a := (Bool.and_eq_true _ _).mp z
  refine ⟨hc,h.discounted_budget hc hε j (of_decide_eq_true a.2) e,?_⟩
  intro x δ p hp
  exact ⟨h.discounted_cover hk hc hp τ j e,
    f.on_field (h.residual hk hc j hp) hn ht a.1⟩

theorem adaptive_valid (hk : 0 ≤ k) (hd : 1/2 < d) (ht : 0 < τ) (hn : 0 < n)
    (j : ℕ) (trials : List ℚ) (e : Read) :
    f.Certified k d 0 τ n e (f.adaptive k d τ n j trials e) := by
  rw [adaptive]
  split
  next c h₁ =>
    have a := f.valid_trial h₁
    exact h.accepted hk le_rfl ht hn a.2.1 a.2.2 e
  exact h.planned hk hd ht hn j e

end Physical
end Scene

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Scene.change_pos
#print axioms Kasumi.Drive.Measurement.Scene.enough
#print axioms Kasumi.Drive.Measurement.Scene.Physical.precision_pos
#print axioms Kasumi.Drive.Measurement.Scene.Physical.design_spec
#print axioms Kasumi.Drive.Measurement.Scene.Physical.thermal
#print axioms Kasumi.Drive.Measurement.Scene.admitted_compatible
#print axioms Kasumi.Drive.Measurement.Scene.Physical.realization
#print axioms Kasumi.Drive.Measurement.Scene.Physical.possible
#print axioms Kasumi.Drive.Measurement.Scene.Physical.unique_strength
#print axioms Kasumi.Drive.Measurement.Scene.Physical.simultaneous
#print axioms Kasumi.Drive.Measurement.Packet.norm
#print axioms Kasumi.Drive.Measurement.Trial.get_vector
#print axioms Kasumi.Drive.Measurement.Trial.packet_values
#print axioms Kasumi.Drive.Measurement.Trial.packet_bars
#print axioms Kasumi.Drive.Measurement.Scene.track_answer
#print axioms Kasumi.Drive.Measurement.Scene.budget
#print axioms Kasumi.Drive.Measurement.Scene.Physical.covers
#print axioms Kasumi.Drive.Measurement.Scene.Physical.within
#print axioms Kasumi.Drive.Measurement.Scene.Physical.nonnegative
#print axioms Kasumi.Drive.Measurement.Scene.Physical.margin_eq
#print axioms Kasumi.Drive.Measurement.Scene.Physical.discounted_budget
#print axioms Kasumi.Drive.Measurement.Scene.Physical.discounted_cover
#print axioms Kasumi.Drive.Measurement.Scene.valid_trial
#print axioms Kasumi.Drive.Measurement.Scene.Physical.planned
#print axioms Kasumi.Drive.Measurement.Scene.Physical.accepted
#print axioms Kasumi.Drive.Measurement.Scene.Physical.adaptive_valid
