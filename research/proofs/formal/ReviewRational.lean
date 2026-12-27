import ReviewPhysical
import BoxPowerExact

/-! A rational evaluator. The recurrence, powers and denominator are those of
the original evaluator. The maximum dimensionless step fixes both coefficients. -/
noncomputable section
namespace Kasumi.InstrumentReview
open BuriedFV BuriedFV.Method PressureBox

def meshSize (q : QInput) := (q.steps.map (qClock q)).foldr max (0:ℚ)

def smallerKernel (n : ℕ) (z x : ℚ) : ℚ × ℚ :=
  let k := seriesAt x n
  let v := k.next + z*(k.last-k.next)
  let w := k.power*x
  let b := (1-x)*k.value
  ((b+min k.next v*w)/(1+x), (b+max k.next v*w)/(1+x))

def smallerUpdate (n : ℕ) (z x : ℚ) (r : QAccum) :=
  let k := smallerKernel n z x
  QAccum.mk (r.be/(1+x)) (r.fe*(1-x)) (r.lo*k.1) (r.hi*k.2)

def smallerSweep (q : QInput) (n : ℕ) (z : ℚ) : List ℚ → QAccum → QAccum
  | [], r => r
  | h::H, r => smallerSweep q n z H (smallerUpdate n z (qClock q h) r)

def smallerHeat (q : QInput) (n : ℕ) : QHeat :=
  let y := smallerSweep q n (meshSize q) q.steps ⟨1,1,1,1⟩
  let A := qAvailable q
  ⟨A*(1-y.hi), A*(1-y.lo), A*(1-y.be^2), A*(1-y.fe^2)⟩

theorem mesh_iff (X : List ℚ) (u : ℝ) :
    ((X.foldr max 0:ℚ):ℝ) ≤ u ↔ 0 ≤ u ∧ ∀ x∈X, (x:ℝ) ≤ u := by
  induction X with
  | nil => simp
  | cons x X ih => simp [max_le_iff,ih,and_left_comm,and_assoc]

theorem kernel_eq (n : ℕ) (z x : ℚ) :
    ((smallerKernel n z x).1 : ℝ)=rational n (bot n z) x ∧
    ((smallerKernel n z x).2 : ℝ)=rational n (top n z) x := by
  obtain ⟨_,hn,hl,hp,hv⟩ := series_cast x n
  simp [smallerKernel,bot,top,endpoint,stepDiff,rational,numerator,hn,hl,hp,hv,pow_succ]

variable (q : QInput) (hv : validInput q = true)
include hv
theorem mesh_bound :
    let X := increments (asRange q hv) (qSteps q)
    (∀ x∈X, x ≤ (meshSize q : ℝ)) ∧ (meshSize q : ℝ) ≤ 1/68 := by
  have w := qSchedule q hv
  have hs := small_increments w
  have hm : ((q.steps.map (qClock q)).map (fun v : ℚ => (v:ℝ))) =
      increments (asRange q hv) (qSteps q) := by
    simp [qClock_cast q hv,increments,qSteps,List.map_map,Function.comp_def]
  have lemma1 (t : ℝ) : (meshSize q : ℝ) ≤ t ↔
      0 ≤ t ∧ ∀ x∈increments (asRange q hv) (qSteps q), x ≤ t := by
    rw [meshSize,mesh_iff,←hm]
    simp only [List.forall_mem_map]
  refine ⟨((lemma1 _).mp le_rfl).2,(lemma1 _).mpr ⟨by norm_num,?_⟩⟩
  exact fun x hx => (List.single_le_sum hs.nonneg x hx).trans (pressure_clock w).le

theorem sweep_eq (n : ℕ) (z : ℚ) (H : List ℚ) (r : QAccum) :
    let a := asRange q hv
    let hs := H.map (fun h : ℚ => (h:ℝ))
    let y := smallerSweep q n z H r
    (y.be:ℝ) = r.be*gain a implicitStep hs ∧
    (y.fe:ℝ) = r.fe*gain a predictor hs ∧
    (y.lo:ℝ) = r.lo*mult n (bot n z) (increments a hs) ∧
    (y.hi:ℝ) = r.hi*mult n (top n z) (increments a hs) := by
  induction H generalizing r with
  | nil => simp [smallerSweep,gain,mult,increments]
  | cons h H ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (smallerUpdate n z (qClock q h) r)
    obtain ⟨k₁,k₂⟩ := kernel_eq n z (qClock q h)
    rw [qClock_cast q hv] at k₁ k₂
    simp only [smallerSweep,List.map_cons,h₁,h₂,h₃,h₄,gain_cons,damping]
    simp only [smallerUpdate,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_one,
      k₁,k₂,qClock_cast q hv,increments,List.map_cons,mult_cons]
    simp [div_eq_mul_inv,mul_assoc]

theorem smaller_eq (n : ℕ) :
    let a := asRange q hv
    let H := qSteps q
    let X := increments a H
    let z := (meshSize q:ℝ)
    let y := smallerHeat q n
    (y.lower:ℝ)=available a*(1-mult n (top n z) X) ∧
    (y.upper:ℝ)=available a*(1-mult n (bot n z) X) ∧
    (y.implicitHeat:ℝ)=changeU a implicitStep H ∧
    (y.predictorHeat:ℝ)=changeU a predictor H := by
  obtain ⟨a,b,c₁,d⟩ := sweep_eq q hv n (meshSize q) q.steps ⟨1,1,1,1⟩
  simp [smallerHeat,qAvailable_cast q hv,heat_scale,qSteps,a,b,c₁,d]

theorem bracketed {n : ℕ} (hn : 1≤n) :
    let y := smallerHeat q n
    let e := changeExact (asRange q hv) (qSteps q).sum
    (y.lower:ℝ)≤e ∧ e≤(y.upper:ℝ) := by
  have w := qSchedule q hv
  obtain ⟨hz,hu⟩ := mesh_bound q hv
  obtain ⟨a,b⟩ := enclosed (small_increments w) hn hz (by linarith only [hu])
  obtain ⟨l,h,_,_⟩ := smaller_eq q hv n
  have hp := (available_pos (asRange q hv)).le
  dsimp only
  rw [exact_scale,←increment_sum,l,h]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left b _) hp,
    mul_le_mul_of_nonneg_left (sub_le_sub_left a _) hp⟩

theorem reduced_cost {n : ℕ} (hn : 1≤n) (ht : 0 < q.steps.sum) :
    let eta := qUncertainty q (smallerHeat q n)
    201*eta < 2*costAt q n ∧ (8 ≤ n → 59357*eta < costAt q n) := by
  have hp : 0 < (qSteps q).sum := by rw [←qSteps_sum]; exact_mod_cast ht
  obtain ⟨hz,hu⟩ := mesh_bound q hv
  obtain ⟨_,_,a,b⟩ := physical_certificate (qSchedule q hv) hp hn hz hu
  obtain ⟨l,h,_,_⟩ := smaller_eq q hv n
  have hcount : 0 < (q.count:ℝ) := by exact_mod_cast qCount q hv
  have hmul := mul_pos hcount (available_pos (asRange q hv))
  have eq := width_cast q hv n
  dsimp only
  constructor
  · suffices (201:ℝ)*(qUncertainty q (smallerHeat q n):ℝ) < 2*(costAt q n:ℝ) by
      exact_mod_cast this
    rw [eq,qUncertainty]
    push_cast
    rw [l,h]
    unfold cappedGap at a
    linarith only [mul_lt_mul_of_pos_left a hmul]
  intro hn'
  suffices (59357:ℝ)*(qUncertainty q (smallerHeat q n):ℝ) < (costAt q n:ℝ) by
    exact_mod_cast this
  rw [eq,qUncertainty]
  push_cast
  rw [l,h]
  specialize b hn'
  unfold cappedGap at b
  linarith only [mul_lt_mul_of_pos_left b hmul]

end Kasumi.InstrumentReview
#print axioms Kasumi.InstrumentReview.mesh_iff
#print axioms Kasumi.InstrumentReview.kernel_eq
#print axioms Kasumi.InstrumentReview.mesh_bound
#print axioms Kasumi.InstrumentReview.sweep_eq
#print axioms Kasumi.InstrumentReview.smaller_eq
#print axioms Kasumi.InstrumentReview.bracketed
#print axioms Kasumi.InstrumentReview.reduced_cost
