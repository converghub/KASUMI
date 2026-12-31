import GeneralConservative
import GeneralAllowance
import GeneralGraph
import ImpactAtlasLocalize

/-! Supplement to WP 42. Constituent-resolved weak equations for arbitrary
cellwise C¹ selections of the labels. All coordinates of all currents are
tested, including changes of selection at moving fronts. -/
noncomputable section
namespace Kasumi.General.Window
open Coupled Finset MeasureTheory


section Weight

variable {C E I : Type*} [MeasurableSpace E]

structure Mask (C I : Type*) where
  val : C → I → Scalar
  smooth : ∀ c i, ContDiff ℝ 1 (val c i)

variable (g : Geometry C E) (a : Mask C I) (J : I → C → Current)

def traceAt (i : I) (s : E) (c : C) :=
  normalFlux (J i c) (g.point s) (g.normal s) (g.speed s)

variable [Fintype I]

def weighted (c : C) : Current := fun k x => ∑ i, a.val c i x * J i c k x

def volumeTerm (f : C → X → I → ℝ) (c : C) (x : X) :=
  ∑ i, (a.val c i x * f c x i + ∑ k, dx k (a.val c i) x * J i c k x)

def faceTerm (u : E → I → ℝ) (s : E) : ℝ :=
  ∑ i, let r := a.val (g.plus s) i (g.point s)
       let l := a.val (g.minus s) i (g.point s)
       (r+l)/2 * u s i + (r-l) * (traceAt g J i s (g.plus s) + traceAt g J i s (g.minus s))/2

theorem smooth (h : ∀ i, Smooth (J i)) : Smooth (weighted a J) :=
  fun c k => ContDiff.sum (fun i _ => (a.smooth c i).mul (h i c k))

theorem rate (h : ∀ i, Smooth (J i)) (c : C) (x : X) :
    divergence (weighted a J c) x =
    volumeTerm a J (fun d z i => divergence (J i d) z) c x := by
  have m (k : Slot) : dx k (weighted a J c k) x =
      ∑ i, (a.val c i x * dx k (J i c k) x + dx k (a.val c i) x * J i c k x) := by
    change dx k (fun z => ∑ i, a.val c i z * J i c k z) x = _
    rw [dx_sum (fun i z => a.val c i z * J i c k z)
      (fun i => ((a.smooth c i).mul (h i c k)).differentiable le_rfl x)]
    refine sum_congr rfl fun i _ => ?_
    simp only [dx, fderiv_mul ((a.smooth c i).differentiable le_rfl x)
      ((h i c k).differentiable le_rfl x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  unfold volumeTerm divergence
  simp only [m, mul_sum, ← sum_add_distrib]
  rw [sum_comm]

theorem normal (s : E) (c : C) :
    normalFlux (weighted a J c) (g.point s) (g.normal s) (g.speed s) =
      ∑ i, a.val c i (g.point s) * traceAt g J i s c := by
  simp only [normalFlux, weighted, traceAt, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem jump (s : E) : g.jump (weighted a J) s =
    faceTerm g a J (fun y i => g.jump (J i) y) s := by
  rw [Geometry.jump, normal, normal, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [traceAt, Geometry.jump]
  ring

variable [Fintype C] (φ : Scalar)

/-- No separate integrability of a physical term and a mask correction
is needed to integrate the combined density. -/
structure Balance (f : C → X → I → ℝ) (u : E → I → ℝ) : Prop where
  bulk : g.bulkOK φ (volumeTerm a J f)
  sheet : g.areaOK φ (faceTerm g a J u)
  identity : g.action φ (weighted a J) = g.body φ (volumeTerm a J f) +
    g.sheet φ (faceTerm g a J u)

variable {g J φ}

theorem balance (v : Variation g) (t : Test g.zone φ) (h : ∀ i, Smooth (J i))
    (f : C → X → I → ℝ) (u : E → I → ℝ)
    (d : ∀ c, ∀ᵐ x ∂volume.restrict (g.cell c), ∀ i, divergence (J i c) x = f c x i)
    (e : ∀ᵐ s ∂g.surface, ∀ i, g.jump (J i) s = u s i) : Balance g a J φ f u := by
  have b (c : C) : divergence (weighted a J c) =ᵐ[volume.restrict (g.cell c)] volumeTerm a J f c := by
    filter_upwards [d c] with x hx
    rw [rate a J h]
    simp only [volumeTerm, hx]
  have z : g.jump (weighted a J) =ᵐ[g.surface] faceTerm g a J u := by
    filter_upwards [e] with s hs
    rw [jump]
    simp only [faceTerm, hs]
  have r := smooth a J h
  refine ⟨?_,?_,weak_equation v t r b z⟩
  · intro c
    have m : Continuous (divergence (weighted a J c)) :=
      continuous_finset_sum _ (fun k _ => dx_cont (r c k) k)
    apply ((m.mul t.smooth.continuous).integrable_of_hasCompactSupport
      (μ := volume) t.compact.mul_left).restrict.congr
    filter_upwards [b c] with x hx
    exact congrArg (· * φ x) hx
  · have y := integrable_finset_sum (μ := g.surface) univ (fun k _ =>
      v.finite k (fun c x => weighted a J c k x * φ x) (fun c => t.product (r c k)))
    apply y.congr
    filter_upwards [z] with s hs
    rw [← hs]
    simp only [Geometry.jump, normalFlux, Geometry.edge, Geometry.covector, ← sum_sub_distrib,
      sum_mul]
    apply sum_congr rfl
    intro k _
    ring

end Weight

section Flow

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] (p : Flow C E I)

/-- The symmetric split is a convention. Its sum is the actual drag power. -/
def share (c : C) (x : X) (i : I) :=
  (∑ j, workAt (p.transfer c x) (fun l => (p.atPoint c x l).velocity) i j)/2

def exchange (c : C) (x : X) (i : I) :=
  p.input c x i - Bulk.dot (p.atPoint c x i).velocity (actionAt (p.transfer c x) i) -
    share p c x i

def heating (c : C) (x : X) (i : I) :=
  (p.atPoint c x i).compression + (p.atPoint c x i).viscous + share p c x i + exchange p c x i

def faceHeat (s : E) (i : I) :=
  (p.face s i).compression + (p.face s i).shock + (p.face s i).slip

theorem share_sum (c : C) (x : X) : ∑ i, share p c x i = p.drag c x := by
  simp only [share, ← sum_div, Flow.drag, dragAt]

variable {p} {c : C} {x : X}

theorem conservative (h : Interior p c x) :
    (∀ i, 0 ≤ share p c x i) ∧ (∑ i, exchange p c x i) = 0 := by
  refine ⟨fun i => div_nonneg (sum_nonneg fun j _ => h.dissipate i j) zero_le_two,?_⟩
  simp only [exchange, sum_sub_distrib, h.energy, share_sum, Flow.drag, drag_formula h.reaction]
  ring

theorem heat_eq (h : Interior p c x) (i : I) :
    divergence ((p.field c i).thermal) x = heating p c x i := by
  change (p.atPoint c x i).thermalRate = _
  rw [Bulk.Point.heat (h.laws i)]
  simp only [heating, exchange, Flow.atPoint]
  ring

variable [Fintype C] (p : Flow C E I) (a : Mask C I) (φ : Scalar)

/-- All 17 equations and their thermal consequence. The last two
kinematic currents retain their sheet sources until compatibility is used. -/
structure System : Prop where
  mass : Balance p.geo a (fun i => p.current i Bulk.Field.mass) φ (fun _ _ _ => 0) (fun _ _ => 0)
  momentum : ∀ j, Balance p.geo a (fun i => p.current i (fun b => b.momentum j)) φ
    (fun c x i => actionAt (p.transfer c x) i j) (fun s i => -(p.face s i).surfaceForce j)
  total : Balance p.geo a (fun i => p.current i Bulk.Field.total) φ p.input
    (fun s i => -(p.face s i).surfaceWork)
  piola : ∀ r, let J := fun i => p.current i (fun b => b.column r)
    Balance p.geo a J φ (fun _ _ _ => 0) (fun s i => p.geo.jump (J i) s)
  evolution : ∀ j r, let J := fun i => p.current i (fun b => b.evolution j r)
    Balance p.geo a J φ (fun _ _ _ => 0) (fun s i => p.geo.jump (J i) s)
  thermal : Balance p.geo a (fun i => p.current i Bulk.Field.thermal) φ (heating p) (faceHeat p)

variable {p φ}

theorem system (h : Solution p) (t : Test p.geo.zone φ) : System p a φ := by
  constructor
  · refine balance a h.geometry t h.regular.mass _ _ ?_ ?_
    · intro d
      filter_upwards [h.interior d] with y hy using fun i => (hy.laws i).mass
    · filter_upwards [h.transmission] with s hs
      intro i
      have m := Face.Pair.mass (hs i)
      simp only [Face.Pair.massJump, Flow.face, ← normal_mass] at m
      exact m
  · intro j
    refine balance a h.geometry t (fun i => h.regular.momentum i j) _ _ ?_ ?_
    · intro d
      filter_upwards [h.interior d] with y hy using fun i => (hy.laws i).momentum j
    · filter_upwards [h.transmission] with s hs
      intro i
      have m := Face.Pair.momentum (hs i) j
      simp only [Face.Pair.momentumJump, Pi.sub_apply, Flow.face, ← normal_momentum] at m
      exact m
  · refine balance a h.geometry t h.regular.energy _ _ ?_ ?_
    · intro d
      filter_upwards [h.interior d] with y hy using fun i => (hy.laws i).energy
    · filter_upwards [h.transmission] with s hs
      intro i
      have m := Face.Pair.energy (hs i)
      simp only [Face.Pair.energyJump, Flow.face, ← normal_energy] at m
      exact m
  · intro r
    refine balance a h.geometry t (fun i => h.regular.piola i r) _ _ ?_ (by simp)
    intro d
    filter_upwards [h.interior d] with y hy using fun i => (hy.laws i).piola r
  · intro j r
    refine balance a h.geometry t (fun i => h.regular.evolution i j r) _ _ ?_ (by simp)
    intro d
    filter_upwards [h.interior d] with y hy using fun i => (hy.laws i).evolution j r
  · refine balance a h.geometry t h.regular.thermal _ _ ?_ ?_
    · intro d
      filter_upwards [h.interior d] with y hy using heat_eq hy
    · filter_upwards [h.transmission] with s hs
      intro i
      have m := Face.Pair.heat (hs i)
      simp only [Face.Pair.thermalJump, Flow.face, ← normal_thermal] at m
      exact m

end Flow

section Single

variable {C E I : Type*} [MeasurableSpace E] [Fintype I] (g : Geometry C E)
    (J : I → C → Current) [DecidableEq I] (i : I)

def single (C : Type*) : Mask C I :=
  ⟨fun _ j _ => if i = j then 1 else 0, fun _ _ => contDiff_const⟩

theorem select : weighted (single i C) J = J i := by
  funext c k x
  simp [weighted, single]

theorem volume_single (f : C → X → I → ℝ) :
    volumeTerm (single i C) J f = fun c x => f c x i := by
  funext c x
  simp [volumeTerm, single, dx]

theorem face_single (u : E → I → ℝ) :
    faceTerm g (single i C) J u = fun s => u s i := by
  funext s
  have r (j : I) : ((if i = j then 1 else 0 : ℝ)+(if i = j then 1 else 0))/2 =
      (if i = j then 1 else 0 : ℝ) := by ring
  simp only [faceTerm, single, r, sub_self, zero_mul, zero_div, add_zero]
  simp

variable [Fintype C] {g J} {φ : Scalar} {p : Flow C E I}

theorem selected {f : C → X → I → ℝ} {u : E → I → ℝ}
    (b : Balance g (single i C) J φ f u) :
    g.action φ (J i) = g.body φ (fun c x => f c x i) + g.sheet φ (fun s => u s i) := by
  simpa only [select, volume_single, face_single] using b.identity

/-- In particular, the internal momentum and energy exchanges are visible
in the equations before cancellation over the complete mixture. -/
theorem constituent (h : Solution p) (t : Test p.geo.zone φ) :
    (∀ j, p.geo.action φ (p.current i (fun b => b.momentum j)) =
      p.geo.body φ (fun c x => actionAt (p.transfer c x) i j) +
      p.geo.sheet φ (fun s => -(p.face s i).surfaceForce j)) ∧
    p.geo.action φ (p.current i Bulk.Field.total) =
      p.geo.body φ (fun c x => p.input c x i) + p.geo.sheet φ (fun s => -(p.face s i).surfaceWork) ∧
    p.geo.action φ (p.current i Bulk.Field.thermal) =
      p.geo.body φ (fun c x => heating p c x i) + p.geo.sheet φ (fun s => faceHeat p s i) := by
  have m := system (single i C) h t
  exact ⟨fun j => selected i (m.momentum j),selected i m.total,selected i m.thermal⟩

end Single

section Median

/-! Data uncertainty for the zero-sum exchange. The radius is an exact
support function for a box cut by conservation. No ordering, positivity,
or distinction among the mask values is assumed. -/


variable {I : Type*} [Fintype I] (w r : I → ℝ) (z : ℝ)

def below := ∑ i, if w i < z then r i else 0
def above := ∑ i, if z < w i then r i else 0
def ties := ∑ i, if w i = z then r i else 0
def through := ∑ i, if w i ≤ z then r i else 0
def cost := ∑ i, |w i - z| * r i

def Median : Prop :=
  below w r z ≤ above w r z + ties w r z ∧ above w r z ≤ below w r z + ties w r z

def Allowed (v : I → ℝ) : Prop := (∑ i, v i) = 0 ∧ ∀ i, |v i| ≤ r i

theorem split :
    below w r z + ties w r z = through w r z ∧
    through w r z + above w r z = ∑ i, r i := by
  constructor
  · rw [below, ties, through, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (w i) z with h|h|h
    · simp [h,h.ne,h.le]
    · simp [h]
    · simp [not_le.mpr h,not_lt.mpr h.le,h.ne']
  · rw [through, above, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_or_gt (w i) z with h|h
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mpr h]

theorem median (hr : ∀ i, 0 ≤ r i) : ∃ z, Median w r z := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0,by simp [Median,below,above,ties]⟩
  | inr h =>
    let T := ∑ i, r i
    have pos : 0 ≤ T := sum_nonneg (fun i _ => hr i)
    let S := univ.filter (fun i => T ≤ 2 * through w r (w i))
    have ne : S.Nonempty := by
      obtain ⟨j,hj,m⟩ := exists_max_image univ w univ_nonempty
      have b : through w r (w j) = T := sum_congr rfl (fun i hi => if_pos (m i hi))
      exact ⟨j,mem_filter.mpr ⟨hj,by rw [b]; linarith only [pos]⟩⟩
    obtain ⟨j,hj,m⟩ := exists_min_image S w ne
    have hi : T ≤ 2 * through w r (w j) := (mem_filter.mp hj).2
    have lo : 2 * below w r (w j) ≤ T := by
      let L := univ.filter (fun i => w i < w j)
      by_cases n : L.Nonempty
      · obtain ⟨i,hi,u⟩ := exists_max_image L w n
        have e : below w r (w j) = through w r (w i) := by
          apply sum_congr rfl
          intro l hl
          have b : w l < w j ↔ w l ≤ w i := ⟨fun t => u l (mem_filter.mpr ⟨hl,t⟩),
            fun t => t.trans_lt (mem_filter.mp hi).2⟩
          simp only [b]
        rw [e]
        by_contra! y
        exact (not_le.mpr (mem_filter.mp hi).2) (m i (mem_filter.mpr ⟨mem_univ i,y.le⟩))
      · have e : below w r (w j) = 0 :=
          sum_eq_zero fun i hi => if_neg (fun t => n ⟨i,mem_filter.mpr ⟨hi,t⟩⟩)
        rw [e, mul_zero]
        exact pos
    obtain ⟨x,y⟩ := split w r (w j)
    change through w r (w j) + above w r (w j) = T at y
    exact ⟨w j,by constructor <;> linarith only [lo,hi,x,y]⟩

theorem upper {v : I → ℝ} (h : Allowed r v) : |∑ i, w i * v i| ≤ cost w r z := by
  have e : (∑ i, (w i-z) * v i) = ∑ i, w i * v i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, h.1, mul_zero, sub_zero]
  rw [← e]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.2 i) (abs_nonneg _)

end Median

section Sharp

variable {I : Type*} [Fintype I] {w r : I → ℝ} {z : ℝ}

theorem sharp (hr : ∀ i, 0 ≤ r i) (h : Median w r z) :
    ∃ v, Allowed r v ∧ (∑ i, w i * v i) = cost w r z := by
  let a := above w r z
  let b := below w r z
  let c := ties w r z
  have hc : 0 ≤ c := sum_nonneg fun i _ => ite_nonneg (hr i) le_rfl
  have ht : |b-a| ≤ c := abs_le.mpr (by
    change b ≤ a+c ∧ a ≤ b+c at h
    constructor <;> linarith only [h.1,h.2])
  have slope : ∃ t : ℝ, |t| ≤ 1 ∧ t*c = b-a := by
    rcases hc.eq_or_lt with e|e
    · refine ⟨0,by simp,?_⟩
      rw [zero_mul]
      exact (abs_nonpos_iff.mp (ht.trans e.ge)).symm
    · refine ⟨(b-a)/c,?_, div_mul_cancel₀ _ e.ne'⟩
      rw [abs_div, abs_of_pos e, div_le_iff₀ e, one_mul]
      exact ht
  obtain ⟨t,lt,et⟩ := slope
  let v := fun i => (if z < w i then r i else 0) - (if w i < z then r i else 0) +
    t * (if w i = z then r i else 0)
  have ev : (∑ i, v i) = 0 := by
    simp only [v,sum_add_distrib,sum_sub_distrib,← mul_sum]
    change a-b+t*c = 0
    rw [et]
    ring
  refine ⟨v,⟨ev,?_⟩,?_⟩
  · intro i
    rcases lt_trichotomy (w i) z with h|h|h
    · simp [v,h,not_lt.mpr h.le,h.ne,abs_of_nonneg (hr i)]
    · simp only [v,h,lt_self_iff_false, if_false, if_true, sub_zero, zero_add, abs_mul,
        abs_of_nonneg (hr i)]
      exact mul_le_of_le_one_left (hr i) lt
    · simp [v,h,not_lt.mpr h.le,h.ne',abs_of_nonneg (hr i)]
  · have e : (∑ i, (w i-z)*v i) = ∑ i, w i*v i := by
      simp only [sub_mul,sum_sub_distrib,← mul_sum,ev,mul_zero,sub_zero]
    rw [← e]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (w i) z with h|h|h
    · simp [v,h,not_lt.mpr h.le,h.ne,abs_of_neg (sub_neg.mpr h)]
      ring
    · simp [h]
    · simp [v,h,not_lt.mpr h.le,h.ne',abs_of_pos (sub_pos.mpr h)]

theorem optimal (hr : ∀ i, 0 ≤ r i) (h : Median w r z) (y : ℝ) :
    cost w r z ≤ cost w r y := by
  obtain ⟨v,hv,e⟩ := sharp hr h
  rw [← e]
  exact (le_abs_self _).trans (upper w r y hv)

/-- Exact interval even if a biased estimate is allowed. This concerns
all conservative errors in the specified box, without assuming that every
error can be generated by a solution of a particular material law. -/
theorem radius (hr : ∀ i, 0 ≤ r i) (h : Median w r z) (t B : ℝ) :
    (∃ g : ℝ, ∀ v, Allowed r v → |g - (t + ∑ i, w i * v i)| ≤ B) ↔ cost w r z ≤ B := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨v,hv,e⟩ := sharp hr h
    have hn : Allowed r (fun i => -v i) :=
      ⟨by rw [sum_neg_distrib,hv.1,neg_zero],fun i => by rw [abs_neg];exact hv.2 i⟩
    have a := (abs_le.mp (hg v hv)).1
    have b := (abs_le.mp (hg _ hn)).2
    simp only [mul_neg,sum_neg_distrib] at b
    linarith only [a,b,e]
  · intro hy
    refine ⟨t,fun v hv => ?_⟩
    rw [sub_add_cancel_left,abs_neg]
    exact (upper w r z hv).trans hy

theorem single_phase {s : I → Prop} [DecidablePred s] (hr : ∀ i, 0 ≤ r i) (t B : ℝ) :
    (∃ g : ℝ, ∀ v, Allowed r v → |g - (t + ∑ i, if s i then v i else 0)| ≤ B) ↔
    min (∑ i, if s i then r i else 0) (∑ i, if s i then 0 else r i) ≤ B := by
  let f : I → ℝ := fun i => if s i then 1 else 0
  let P := ∑ i, if s i then r i else 0
  let Q := ∑ i, if s i then 0 else r i
  have h₀ : above f r 0 = P ∧ below f r 0 = 0 ∧ ties f r 0 = Q ∧ cost f r 0 = P := by
    simp [above, below, ties, cost, P, Q, f, apply_ite, ite_mul]
    exact sum_eq_zero fun i _ => by by_cases h : s i <;> simp [h]
  have h₁ : above f r 1 = 0 ∧ below f r 1 = Q ∧ ties f r 1 = P ∧ cost f r 1 = Q := by
    simp [above, below, ties, cost, P, Q, f, apply_ite, ite_mul, ite_sub]
    constructor
    · exact sum_eq_zero fun i _ => by norm_num
    · exact sum_congr rfl fun i _ => by by_cases h : s i <;> simp [h]
  have hp : 0 ≤ P := sum_nonneg fun i _ => ite_nonneg (hr i) le_rfl
  have hq : 0 ≤ Q := sum_nonneg fun i _ => ite_nonneg le_rfl (hr i)
  have hx : ∃ z, Median f r z ∧ cost f r z = min P Q := by
    rcases le_total P Q with e|e
    · refine ⟨0,?_,h₀.2.2.2.trans (min_eq_left e).symm⟩
      rw [Median,h₀.1,h₀.2.1,h₀.2.2.1,zero_add]
      exact ⟨add_nonneg hp hq,e⟩
    · refine ⟨1,?_,h₁.2.2.2.trans (min_eq_right e).symm⟩
      rw [Median,h₁.1,h₁.2.1,h₁.2.2.1,zero_add]
      exact ⟨e,add_nonneg hq hp⟩
  obtain ⟨z,m,k⟩ := hx
  have e := radius hr m t B
  rw [k] at e
  simpa only [P,Q,f,ite_mul,one_mul,zero_mul] using e

end Sharp

section Estimate

variable {C E I : Type*} [MeasurableSpace E] [Fintype I]

theorem subtract {S : Type*} [MeasurableSpace S] {μ : Measure S} {f a b ψ : S → ℝ}
    (h : ∀ᵐ s ∂μ, |f s - a s| ≤ b s)
    (i : Integrable (fun s => f s * ψ s) μ) (j : Integrable (fun s => a s * ψ s) μ)
    (m : Integrable (fun s => b s * |ψ s|) μ) :
    |(∫ s, f s * ψ s ∂μ) - ∫ s, a s * ψ s ∂μ| ≤ ∫ s, b s * |ψ s| ∂μ := by
  rw [← integral_sub i j]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (i.sub j).abs m
  filter_upwards [h] with s hs
  simpa only [Pi.sub_apply, ← sub_mul, abs_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg (ψ s))

variable [Fintype C] {g : Geometry C E} {a : Mask C I} {J : I → C → Current}
    {φ : Scalar} {f : C → X → I → ℝ} {u : E → I → ℝ}

theorem bound (m : Balance g a J φ f u)
    {v b : C → Scalar} {s d : E → ℝ}
    (iv : g.bulkOK φ v) (is : g.areaOK φ s)
    (ib : g.bulkOK (fun x => |φ x|) b) (id : g.areaOK (fun x => |φ x|) d)
    (vb : ∀ c, ∀ᵐ x ∂volume.restrict (g.cell c), |volumeTerm a J f c x - v c x| ≤ b c x)
    (sd : ∀ᵐ y ∂g.surface, |faceTerm g a J u y - s y| ≤ d y) :
    |g.action φ (weighted a J) - (g.body φ v + g.sheet φ s)| ≤
      g.body (fun x => |φ x|) b + g.sheet (fun x => |φ x|) d := by
  rw [m.identity, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (subtract (ψ := fun y => φ (g.point y)) sd m.sheet is id))
  rw [Geometry.body, Geometry.body, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ =>
    subtract (ψ := φ) (vb c) (m.bulk c) (iv c) (ib c))

variable (p : Flow C E I) (a : Mask C I)

def thermal (i : I) := p.current i Bulk.Field.thermal
def testedVolume (e : C → X → I → ℝ) := volumeTerm a (thermal p) fun c x i =>
  (p.atPoint c x i).compression + (p.atPoint c x i).viscous + share p c x i + e c x i
def testedFace := faceTerm p.geo a (thermal p) (faceHeat p)
def actualVolume (c : C) (x : X) (i : I) := (p.atPoint c x i).thermalRate
def actualFace (s : E) (i : I) := (p.face s i).thermalJump
def average (s : E) (i : I) :=
  (a.val (p.geo.plus s) i (p.geo.point s) + a.val (p.geo.minus s) i (p.geo.point s))/2

def bulkBudget (ε : C → X → I → Bulk.Row) (r : C → X → I → ℝ)
    (z : C → Scalar) (c : C) (x : X) :=
  (∑ i, |a.val c i x| * Bulk.radius (p.atPoint c x i).weights (ε c x i)) +
    cost (fun i => a.val c i x) (r c x) (z c x)

def faceBudget (β : E → I → ℝ) (s : E) := ∑ i, |average p a s i| * β s i

variable {p}

theorem actual (h : Reconstruction p) (t : Test p.geo.zone φ) :
    Balance p.geo a (thermal p) φ (actualVolume p) (actualFace p) := by
  refine balance a h.geometry t h.currents _ _ ?_ ?_
  · intro c
    filter_upwards with x using fun _ => rfl
  · filter_upwards with s
    intro i
    simp only [actualFace, Face.Pair.thermalJump, Flow.face, ← normal_thermal]
    rfl

omit [Fintype C] in
theorem bulk_bound {c : C} {x : X}
    (m : (∀ i, (p.atPoint c x i).Regular) ∧
        Paired (p.transfer c x) ∧ ∑ i, p.input c x i = 0)
    (e r : C → X → I → ℝ) (ε : C → X → I → Bulk.Row) (z : C → Scalar)
    (row : ∀ i j, |(p.atPoint c x i).residuals j| ≤ ε c x i j)
    (center : ∑ i, e c x i = 0) (box : ∀ i, |exchange p c x i - e c x i| ≤ r c x i) :
    |volumeTerm a (thermal p) (actualVolume p) c x - testedVolume p a e c x| ≤
    bulkBudget p a ε r z c x := by
  have ok : Allowed (r c x) (fun i => exchange p c x i - e c x i) :=
    ⟨by
      rw [sum_sub_distrib,center,sub_zero]
      simp only [exchange, sum_sub_distrib, m.2.2, share_sum, Flow.drag, drag_formula m.2.1]
      ring,box⟩
  have eq : volumeTerm a (thermal p) (actualVolume p) c x - testedVolume p a e c x =
      (∑ i, a.val c i x * (p.atPoint c x i).defect) +
      ∑ i, a.val c i x * (exchange p c x i - e c x i) := by
    rw [testedVolume,volumeTerm,volumeTerm,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [actualVolume,Bulk.Point.residual (m.1 i)]
    simp only [exchange,Flow.atPoint]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (upper _ _ (z c x) ok))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,Bulk.Point.defect_work]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (row i j) (abs_nonneg _)

omit [Fintype C] in
theorem sheet_bound {s : E} (β : E → I → ℝ)
    (delta : ∀ i, |actualFace p s i - faceHeat p s i| ≤ β s i) :
    |faceTerm p.geo a (thermal p) (actualFace p) s - testedFace p a s| ≤ faceBudget p a β s := by
  rw [testedFace,faceTerm,faceTerm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  dsimp only
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (delta i) (abs_nonneg _)

/-- Reference-free enclosure for a weighted thermal balance. The gradient
and jump of the selection are accounted for on both sides, so only mean
face weights multiply the sheet defects. The centers e must be conservative. -/
theorem certificate (h : Reconstruction p) (t : Test p.geo.zone φ)
    (e r : C → X → I → ℝ) (ε : C → X → I → Bulk.Row) (β : E → I → ℝ) (z : C → Scalar)
    (cells : ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c),
      (∀ i j, |(p.atPoint c x i).residuals j| ≤ ε c x i j) ∧
      (∑ i, e c x i) = 0 ∧ ∀ i, |exchange p c x i - e c x i| ≤ r c x i)
    (cuts : ∀ᵐ s ∂p.geo.surface, ∀ i, |actualFace p s i - faceHeat p s i| ≤ β s i)
    (iv : p.geo.bulkOK φ (testedVolume p a e)) (is : p.geo.areaOK φ (testedFace p a))
    (ib : p.geo.bulkOK (fun x => |φ x|) (bulkBudget p a ε r z))
    (id : p.geo.areaOK (fun x => |φ x|) (faceBudget p a β)) :
    |p.geo.action φ (weighted a (thermal p)) -
      (p.geo.body φ (testedVolume p a e) + p.geo.sheet φ (testedFace p a))| ≤
    p.geo.body (fun x => |φ x|) (bulkBudget p a ε r z) +
      p.geo.sheet (fun x => |φ x|) (faceBudget p a β) := by
  refine bound (actual a h t) iv is ib id ?_ ?_
  · intro c
    filter_upwards [h.regular c,cells c] with x hx bx
    exact bulk_bound a hx e r ε z bx.1 bx.2.1 bx.2.2
  · filter_upwards [cuts] with s hs using sheet_bound a β hs

end Estimate

end Kasumi.General.Window
end

/-! Any finite binary arrangement of moving C¹ coordinate graphs in
an open space-time domain gives an actual Geometry. The two outer
traces are used even when cuts share a patch. -/
noncomputable section
namespace Kasumi.General.Arrangement
open Coupled MeasureTheory Finset
open Impact.Atlas hiding Test Smooth
open scoped Topology

section Root

variable {C : Type}

structure Node (C : Type) where
  graph : Graph
  left : Patch C
  right : Patch C

instance : MeasurableSpace (Node C) := ⊤
instance : MeasurableSingletonClass (Node C) := ⟨fun _ => trivial⟩

abbrev Site (C : Type) := Node C × Vec

def visible (e : Site C) := meet e.1.graph e.1.left e.1.right e.2
def atSite (e : Site C) := face e.1.graph e.2

def Spatial : Patch C → Prop
  | .leaf _ => True
  | .split g l r => g.n ≠ 0 ∧ Spatial l ∧ Spatial r

def nodeMeasure (d : Node C) (A : Set X) : Measure (Site C) :=
  Measure.map (Prod.mk d) ((volume.restrict (face d.graph ⁻¹' A)).withDensity
    (MovingGraph.density d.graph))

/-- Descendants see open sides. Equal patches are consequently counted
at the outer cut only, with their actual adjacent labels. -/
def surfaces : Patch C → Set X → Measure (Site C)
  | .leaf _, _ => 0
  | .split g l r, A => surfaces l (A ∩ side g (-1)) +
      surfaces r (A ∩ side g 1) + nodeMeasure ⟨g,l,r⟩ A

def geo (p : Patch C) (U : Set X) : Geometry C (Site C) where
  zone := U
  cell c := U ∩ {x | select p x = c}
  surface := surfaces p U
  point := atSite
  minus e := (visible e).l
  plus e := (visible e).r
  normal e := (MovingGraph.geometry e.1.graph).normal e.2
  speed e := (MovingGraph.geometry e.1.graph).speed e.2

theorem cells (p : Patch C) {U : Set X} (hu : IsOpen U) (c : C) : MeasurableSet ((geo p U).cell c) := by
  apply hu.measurableSet.inter
  change MeasurableSet {x | select p x = c}
  induction p with
  | leaf u =>
    by_cases h : u = c <;> simp [select,h]
  | split g l r hl hr =>
    let A := {x | level g x ≤ 0}
    have ha : MeasurableSet A := (isClosed_le (level_smooth g).continuous continuous_const).measurableSet
    have he : {x | select (.split g l r) x = c} =
        A ∩ {x | select l x = c} ∪ Aᶜ ∩ {x | select r x = c} := by
      ext x
      by_cases h : level g x ≤ 0 <;> simp [A,select,h]
    rw [he]
    exact (ha.inter hl).union (ha.compl.inter hr)

theorem cover (p : Patch C) {U : Set X} (x : X) (hx : x ∈ U) : ∃! c, x ∈ (geo p U).cell c :=
  ⟨select p x, ⟨hx,rfl⟩, fun _ h => Eq.symm h.2⟩

variable {p : Patch C} {A : Set X} {φ : Scalar} {F : Edge C → ℝ}
    {H : Site C → ℝ}

theorem node (d : Node C) (ha : MeasurableSet A) (hn : d.graph.n ≠ 0)
    (h : Nice (F ∘ meet d.graph d.left d.right))
    (e : ∀ y : Vec, MovingGraph.jac d.graph y * H (d,y) = F (visible (d,y)))
    (m : Nice φ) (hc : HasCompactSupport φ) :
    Integrable (fun s => H s * φ (atSite s)) (nodeMeasure d A) ∧
    (∫ s, H s * φ (atSite s) ∂nodeMeasure d A) =
      area d.graph (F ∘ meet d.graph d.left d.right) (A.indicator φ) := by
  let g := d.graph
  let μ : Measure Vec := volume.restrict (face g ⁻¹' A)
  let J := fun y => F (visible (d,y)) * φ (face g y)
  have hi : Integrable J volume := area_able g h m hc
  have hd : ∀ᵐ y ∂μ, MovingGraph.density g y < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have b : MeasurableEmbedding (Prod.mk d : Vec → Site C) := measurableEmbedding_prodMk_left d
  have t (y : Vec) : (MovingGraph.density g y).toReal • (H (d,y) * φ (atSite (d,y))) = J y := by
    rw [smul_eq_mul,MovingGraph.density,ENNReal.toReal_ofReal (MovingGraph.jac_pos g hn y).le,
      ← mul_assoc,e]
    rfl
  constructor
  · rw [nodeMeasure,b.integrable_map_iff,
      integrable_withDensity_iff_integrable_smul' (MovingGraph.density_meas g) hd]
    simp only [Function.comp_apply,t]
    exact hi.restrict
  · rw [nodeMeasure,b.integral_map,
      integral_withDensity_eq_integral_toReal_smul (MovingGraph.density_meas g) hd]
    simp only [t]
    change (∫ y in face g ⁻¹' A, J y) = _
    rw [← integral_indicator (ha.preimage (face_cont g).measurable)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : face g y ∈ A
    · exact (Set.indicator_of_mem (show y ∈ face g ⁻¹' A from hy) J).trans
        (congrArg (F (visible (d,y)) * ·) (Set.indicator_of_mem hy φ).symm)
    · rw [Set.indicator_of_not_mem (show y ∉ face g ⁻¹' A from hy)]
      change 0 = F (visible (d,y)) * A.indicator φ (face g y)
      rw [Set.indicator_of_not_mem hy, mul_zero]

end Root

section Patch

variable {C : Type} {p : Patch C} {A : Set X} {φ : Scalar}
    {F : Edge C → ℝ} {H : Site C → ℝ}

/-- The recursive account of a sheet source is the integral against a
single positive measure with the spatial surface Jacobian. -/
theorem sheet (q : Spatial p) (ha : MeasurableSet A) (h : RegularFaces F p)
    (e : ∀ (d : Node C), d.graph.n ≠ 0 → ∀ y, MovingGraph.jac d.graph y * H (d,y) =
      F (visible (d,y))) (m : Nice φ) (hc : HasCompactSupport φ) :
    Integrable (fun s => H s * φ (atSite s)) (surfaces p A) ∧
    (∫ s, H s * φ (atSite s) ∂surfaces p A) = surface p F (A.indicator φ) := by
  induction p generalizing A with
  | leaf c => simp [surfaces,surface_leaf]
  | split g l r hl hr =>
    rw [Spatial] at q
    rw [RegularFaces] at h
    obtain ⟨il,el⟩ := hl q.2.1 (ha.inter (side_open g (-1)).measurableSet) h.1
    obtain ⟨ir,er⟩ := hr q.2.2 (ha.inter (side_open g 1).measurableSet) h.2.1
    obtain ⟨in₀,en⟩ := node ⟨g,l,r⟩ ha q.1 h.2.2 (e _ q.1) m hc
    rw [surfaces]
    refine ⟨(il.add_measure ir).add_measure in₀, ?_⟩
    rw [integral_add_measure (il.add_measure ir) in₀, integral_add_measure il ir,
      el, er, en, surface_split, Set.indicator_indicator, Set.indicator_indicator,
      Set.inter_comm _ A, Set.inter_comm (side g 1) A]

variable (k : Slot) (f : C → Scalar)

def oneSlot (c : C) : Current := fun j => if j = k then f c else 0

theorem oneSmooth (h : ∀ c, ContDiff ℝ 1 (f c)) : Impact.Atlas.Smooth p (oneSlot k f) := by
  have all (d : Patch C) : Every (fun a => ∀ j, ContDiff ℝ 1 (oneSlot k f a j)) d := by
    induction d with
    | leaf c =>
      intro j
      by_cases hj : j = k
      · simp only [oneSlot, if_pos hj]
        exact h c
      · simp only [oneSlot,if_neg hj]
        exact contDiff_const
    | split g l r hl hr => exact ⟨hl,hr⟩
  exact all p

theorem jump_eq (p : Patch C) (U : Set X) (d : Node C) (hn : d.graph.n ≠ 0) (y : Vec) :
    MovingGraph.jac d.graph y * (geo p U).edge k f (d,y) =
      jump (oneSlot k f) (visible (d,y)) := by
  have hc : (geo p U).covector (d,y) k = MovingGraph.slope d.graph k y /
      MovingGraph.jac d.graph y := MovingGraph.conormal d.graph k y
  rw [Geometry.edge,hc,← mul_assoc,mul_div_cancel₀ _ (MovingGraph.jac_pos d.graph hn y).ne']
  simp [jump,normal,Impact.Wedge.work,oneSlot,ite_apply,ite_mul,point,geo,MovingGraph.slope,
    visible,meet,atSite]
  ring

/-- No test on a buried part of a descendant graph is required. -/
theorem sites (q : Spatial p) (ha : MeasurableSet A) (P : Edge C → Prop) :
    (∀ᵐ e ∂surfaces p A, P (visible e)) ↔ OnEdges P p A := by
  induction p generalizing A with
  | leaf c => simp [surfaces,OnEdges]
  | split g l r hl hr =>
    rw [Spatial] at q
    let d : Node C := ⟨g,l,r⟩
    have b : MeasurableEmbedding (Prod.mk d : Vec → Site C) := measurableEmbedding_prodMk_left d
    have j : (∀ᵐ e ∂nodeMeasure d A, P (visible e)) ↔
        ∀ᵐ y ∂volume, face g y ∈ A → P (meet g l r y) := by
      rw [nodeMeasure,b.ae_map_iff,ae_withDensity_iff (MovingGraph.density_meas g),
        ae_restrict_iff' (ha.preimage (face_cont g).measurable)]
      have m (y : Vec) : MovingGraph.density g y ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (MovingGraph.jac_pos g q.1 y)).ne'
      exact ⟨fun t => t.mono fun y hy u => hy u (m y),
        fun t => t.mono fun _ hy u _ => hy u⟩
    rw [surfaces,ae_add_measure_iff,ae_add_measure_iff,
      hl q.2.1 (ha.inter (side_open g (-1)).measurableSet),
      hr q.2.2 (ha.inter (side_open g 1).measurableSet),j,OnEdges,and_assoc]

variable {U : Set X}

theorem spatial_ae (q : Spatial p) (hu : IsOpen U) :
    ∀ᵐ e ∂(geo p U).surface, e.1.graph.n ≠ 0 := by
  have a (d : Patch C) (q : Spatial d) (A : Set X) :
      OnEdges (fun e => e.g.n ≠ 0) d A := by
    induction d generalizing A with
    | leaf _ => trivial
    | split g l r hl hr =>
      rw [Spatial] at q
      exact ⟨hl q.2.1 _,hr q.2.2 _,Filter.Eventually.of_forall fun _ _ => q.1⟩
  exact (sites q hu.measurableSet (fun e => e.g.n ≠ 0)).mpr (a p q _)

theorem normals (q : Spatial p) (hu : IsOpen U) :
    ∀ᵐ e ∂(geo p U).surface, (∑ j : Axis, (geo p U).normal e j * (geo p U).normal e j) = 1 :=
  (spatial_ae q hu).mono fun e he => MovingGraph.unit e.1.graph he e.2

end Patch

section Volume

variable {C : Type} (p : Patch C) (k : Slot) (f : C → Scalar) {φ : Scalar}

theorem oneRate (c : C) (x : X) : density (oneSlot k f) c x = dx k (f c) x := by
  rw [density,divergence,Finset.sum_eq_single k]
  · simp [oneSlot]
  · intro j _ hj
    simp [oneSlot,hj,dx]
  · simp

theorem regular (h : ∀ c, ContDiff ℝ 1 (f c)) :
    Every (fun c => Nice (density (oneSlot k f) c)) p := by
  refine every_mono (oneSmooth (p := p) k f h) ?_
  exact fun _ u => nice (divergence_cont u)

theorem product (h : ∀ c, ContDiff ℝ 1 (f c)) (t : Impact.Atlas.Test φ)
    (u : ∀ c x, f c x * φ x = f c x) (x : X) :
    Impact.Wedge.work φ (readout p (oneSlot k f)) x +
      bulk p (density (oneSlot k f)) x * φ x = dx k (f (select p x)) x := by
  let c := select p x
  have e : dx k (fun y => f c y * φ y) x = dx k (f c) x := by
    rw [show (fun y => f c y * φ y) = f c from funext (u c)]
  simp only [dx, fderiv_mul ((h c).differentiable le_rfl x) (t.smooth.differentiable le_rfl x),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at e
  simp [Impact.Wedge.work,readout,oneSlot,ite_apply,ite_mul,bulk,oneRate]
  change f c x * dx k φ x + dx k (f c) x * φ x = dx k (f c) x
  unfold dx
  linarith only [e]

variable [Fintype C] {U : Set X} (hu : IsOpen U)
include hu

theorem plateau (h : ∀ c, Test (geo p U).zone (f c)) :
    ∃ ψ, Impact.Atlas.Test ψ ∧ tsupport ψ ⊆ U ∧ ∀ c x, f c x * ψ x = f c x := by
  obtain ⟨ψ,t,s,e⟩ := local_plateau hu (isCompact_iUnion
    (fun c => show IsCompact (tsupport (f c)) from (h c).compact)) (Set.iUnion_subset (fun c => (h c).interior))
  refine ⟨ψ,t,s,fun c x => ?_⟩
  by_cases a : f c x = 0
  · rw [a,zero_mul]
  rw [e x (Set.mem_iUnion.mpr ⟨c,subset_tsupport _ a⟩),mul_one]

theorem partition (h : ∀ c, Test (geo p U).zone (f c)) :
    (∫ x, dx k (f (select p x)) x) = ∑ c, ∫ x in (geo p U).cell c, dx k (f c) x := by
  classical
  have t (c : C) : Integrable (dx k (f c)) volume :=
    (dx_cont (h c).smooth k).integrable_of_hasCompactSupport ((h c).compact.fderiv_apply ℝ _)
  simp_rw [← integral_indicator (cells p hu _)]
  rw [← integral_finset_sum _ (fun c _ => (t c).indicator (cells p hu c))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · simp [geo, Set.indicator_apply,hx]
  · have e : fderiv ℝ (f (select p x)) x = 0 := by
      by_contra he
      exact hx ((h (select p x)).interior
        (tsupport_fderiv_subset ℝ (subset_tsupport _ he)))
    simp [geo, Set.indicator_apply,hx,dx,e]

theorem scalar (h : ∀ c, Test (geo p U).zone (f c)) (t : Impact.Atlas.Test φ)
    (u : ∀ c x, f c x * φ x = f c x) :
    (∑ c, ∫ x in (geo p U).cell c, dx k (f c) x) =
      -surface p (jump (oneSlot k f)) φ := by
  have sm := fun c => (h c).smooth
  have a := global_weak (oneSmooth (p := p) k f sm)
  have r := regular p k f sm
  have v : Integrable (fun x => bulk p (density (oneSlot k f)) x * φ x) volume :=
    volume_able (select_nice r) (nice t.smooth.continuous) t.cpt
  have b := a.equation φ t
  rw [decompose r _ (nice t.smooth.continuous) t.cpt, ← add_assoc, volumeTerm,
    ← integral_add (work_integrable a.coeff t) v] at b
  simp only [product p k f sm t u] at b
  rw [← partition p k f hu h]
  exact eq_neg_of_add_eq_zero_left b

end Volume

section Result

variable {C : Type} [Fintype C] {p : Patch C} {U : Set X} (hu : IsOpen U)
include hu

theorem finite_gauss (q : Spatial p) (k : Slot) (f : C → Scalar)
    (h : ∀ c, Test (geo p U).zone (f c)) :
    Integrable ((geo p U).edge k f) (geo p U).surface ∧
    (∑ c, ∫ x in (geo p U).cell c, dx k (f c) x) =
      -∫ e, (geo p U).edge k f e ∂(geo p U).surface := by
  obtain ⟨φ,t,s,u⟩ := plateau p f hu h
  have j := jump_nice (oneSmooth (p := p) k f fun c => (h c).smooth)
  have a := sheet q hu.measurableSet j (jump_eq k f p U) (nice t.smooth.continuous) t.cpt
  have e : (fun s => (geo p U).edge k f s * φ (atSite s)) = (geo p U).edge k f := by
    funext s
    change (geo p U).edge k f s * φ ((geo p U).point s) = _
    rw [Geometry.edge, mul_assoc, sub_mul, u, u]
  rw [e,Set.indicator_eq_self.mpr ((subset_tsupport φ).trans s)] at a
  exact ⟨a.1,(scalar p k f hu h t u).trans (congrArg Neg.neg a.2.symm)⟩

theorem variation (q : Spatial p) : Variation (geo p U) :=
  ⟨fun k f h => (finite_gauss hu q k f h).1,fun k f h => (finite_gauss hu q k f h).2⟩

theorem realization (q : Spatial p) :
    Variation (geo p U) ∧ (∀ x ∈ U, ∃! c, x ∈ (geo p U).cell c) ∧
    ∀ᵐ s ∂(geo p U).surface, (∑ j : Axis, (geo p U).normal s j * (geo p U).normal s j) = 1 :=
  ⟨variation hu q,cover p,normals q hu⟩

omit [Fintype C] in
theorem speed (q : Spatial p) :
    ∀ᵐ e ∂(geo p U).surface, ∀ (z : ℝ → X) (v : X) (t : ℝ),
      HasDerivAt z v t → v 0 = 1 → z t = (geo p U).point e →
      (∀ᶠ r in 𝓝 t, level e.1.graph (z r) = 0) →
      ∑ j, (geo p U).normal e j * v j.succ = (geo p U).speed e := by
  exact (spatial_ae q hu).mono fun e he _ _ _ path clock here inside =>
    MovingGraph.normal_speed e.1.graph he (y := e.2) path clock here inside

end Result

section Orient

variable {C E : Type*} [MeasurableSpace E] (g : Geometry C E) (reverse : E → Bool)

/-- The upstream side need not be the negative graph side. Use a common
orientation across constituents at a given face event. -/
def orient : Geometry C E :=
  { g with
    minus := fun e => if reverse e then g.plus e else g.minus e
    plus := fun e => if reverse e then g.minus e else g.plus e
    speed := fun e => if reverse e then -g.speed e else g.speed e
    normal := fun e => if reverse e then -g.normal e else g.normal e }

theorem edge (k : Slot) (f : C → Scalar) :
    (orient g reverse).edge k f = g.edge k f := by
  funext e
  cases hr : reverse e
  · simp [Geometry.edge,Geometry.covector,orient,hr]
  · cases k using Fin.cases <;> simp [Geometry.edge,Geometry.covector,orient,hr] <;> ring

theorem invariant [Fintype C] (v : Variation g) : Variation (orient g reverse) := by
  constructor
  · intro k f h
    rw [edge]
    exact v.finite k f h
  · intro k f h
    rw [edge]
    exact v.gauss k f h

theorem norm (e : E) :
    (∑ j : Axis, (orient g reverse).normal e j * (orient g reverse).normal e j) =
    ∑ j : Axis, g.normal e j * g.normal e j := by
  cases hr : reverse e <;> simp [orient,hr]

theorem motion (e : E) (v : X)
    (m : ∑ j : Axis, g.normal e j * v j.succ = g.speed e) :
    ∑ j : Axis, (orient g reverse).normal e j * v j.succ = (orient g reverse).speed e := by
  cases hr : reverse e <;> simp [orient,hr,neg_mul,sum_neg_distrib,m]

end Orient

section General

variable {C : Type} [Fintype C] {p : Patch C} {I : Type*} [Fintype I]
  {b : Flow C (Site C) I} {U : Set X} (hu : IsOpen U)
  (rev : Site C → Bool)
include hu

theorem local_to_weak (q : Spatial p) (layout : b.geo = orient (geo p U) rev) (h : RegularCurrents b)
    (cells_ok : ∀ᵐ x ∂volume.restrict U, Interior b (select p x) x)
    (sheets_ok : ∀ᵐ e ∂(geo p U).surface, ∀ i, (b.face e i).Laws) :
    Solution b := by
  constructor
  · rw [layout]
    exact invariant _ rev (variation hu q)
  · rw [layout]
    exact (ae_restrict_iff' hu.measurableSet).mpr (Filter.Eventually.of_forall (cover p))
  · exact h
  · intro c
    rw [layout]
    change ∀ᵐ x ∂volume.restrict ((geo p U).cell c), Interior b c x
    rw [ae_restrict_iff' (cells p hu c)]
    filter_upwards [(ae_restrict_iff' hu.measurableSet).mp cells_ok] with x hx
    rintro ⟨hxU,hc⟩
    change select p x = c at hc
    exact hc ▸ hx hxU
  · rw [layout]
    exact sheets_ok

/-- The geometry hypothesis has been discharged for all spatial trees.
Only the homogeneous version of the kinematic equations needs compatibility. -/
theorem coupled (q : Spatial p) (layout : b.geo = orient (geo p U) rev) (h : RegularCurrents b)
    (cells_ok : ∀ᵐ x ∂volume.restrict U, Interior b (select p x) x)
    (sheets_ok : ∀ᵐ e ∂(geo p U).surface, ∀ i, (b.face e i).Laws)
    {φ : Scalar} (t : Test b.geo.zone φ) (n : ∀ x, 0 ≤ φ x) (f : FiniteHeat b φ)
    (d : Readouts) :
    (∀ a : Window.Mask C I, Window.System b a φ) ∧
    (Compatible b → WeakSystem b φ) ∧
    (∀ i, physical i → 0 ≤ b.eight φ d i) ∧
    (∑ i, b.eight φ d i) = d.stopped + b.outflow φ - b.reversible φ := by
  have sol := local_to_weak hu rev q layout h cells_ok sheets_ok
  exact ⟨fun a => Window.system a sol t,fun k => weak_system sol k t f,
    physical_sign sol n d,eight_balance sol t f d⟩

end General

end Kasumi.General.Arrangement
#print axioms Kasumi.General.Window.smooth
#print axioms Kasumi.General.Window.rate
#print axioms Kasumi.General.Window.normal
#print axioms Kasumi.General.Window.jump
#print axioms Kasumi.General.Window.balance
#print axioms Kasumi.General.Window.share_sum
#print axioms Kasumi.General.Window.conservative
#print axioms Kasumi.General.Window.heat_eq
#print axioms Kasumi.General.Window.system
#print axioms Kasumi.General.Window.select
#print axioms Kasumi.General.Window.volume_single
#print axioms Kasumi.General.Window.face_single
#print axioms Kasumi.General.Window.selected
#print axioms Kasumi.General.Window.constituent
#print axioms Kasumi.General.Window.split
#print axioms Kasumi.General.Window.median
#print axioms Kasumi.General.Window.upper
#print axioms Kasumi.General.Window.sharp
#print axioms Kasumi.General.Window.optimal
#print axioms Kasumi.General.Window.radius
#print axioms Kasumi.General.Window.single_phase
#print axioms Kasumi.General.Window.subtract
#print axioms Kasumi.General.Window.bound
#print axioms Kasumi.General.Window.actual
#print axioms Kasumi.General.Window.bulk_bound
#print axioms Kasumi.General.Window.sheet_bound
#print axioms Kasumi.General.Window.certificate
#print axioms Kasumi.General.Arrangement.cells
#print axioms Kasumi.General.Arrangement.cover
#print axioms Kasumi.General.Arrangement.node
#print axioms Kasumi.General.Arrangement.sheet
#print axioms Kasumi.General.Arrangement.oneSmooth
#print axioms Kasumi.General.Arrangement.jump_eq
#print axioms Kasumi.General.Arrangement.sites
#print axioms Kasumi.General.Arrangement.spatial_ae
#print axioms Kasumi.General.Arrangement.normals
#print axioms Kasumi.General.Arrangement.oneRate
#print axioms Kasumi.General.Arrangement.regular
#print axioms Kasumi.General.Arrangement.product
#print axioms Kasumi.General.Arrangement.plateau
#print axioms Kasumi.General.Arrangement.partition
#print axioms Kasumi.General.Arrangement.scalar
#print axioms Kasumi.General.Arrangement.finite_gauss
#print axioms Kasumi.General.Arrangement.variation
#print axioms Kasumi.General.Arrangement.realization
#print axioms Kasumi.General.Arrangement.speed
#print axioms Kasumi.General.Arrangement.edge
#print axioms Kasumi.General.Arrangement.invariant
#print axioms Kasumi.General.Arrangement.norm
#print axioms Kasumi.General.Arrangement.motion
#print axioms Kasumi.General.Arrangement.local_to_weak
#print axioms Kasumi.General.Arrangement.coupled
