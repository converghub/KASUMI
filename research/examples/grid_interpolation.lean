import grid_trajectory

/-! Rational samples throughout the motion. A pair of consecutive certified frames encloses every accumulated physical heat at each intermediate time. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

/-- Fraction w along the interval from sample n to sample n+1. -/
structure Slice where
  n : ℕ
  w : ℚ

namespace Slice
variable (p : Slice)
def Good (N : ℕ) : Prop := p.n < N ∧ 0 ≤ p.w ∧ p.w ≤ 1

noncomputable def localTime (h : ℝ) := (p.w:ℝ)*h
def clock (u : Units) : ℚ := ((p.n:ℚ)+p.w)/u.T

theorem range {h : ℝ} (hh : 0 < h) (hp : p.Good N) :
    p.localTime h ∈ Set.Icc 0 h :=
  ⟨mul_nonneg (Rat.cast_nonneg.mpr hp.2.1) hh.le,
    mul_le_of_le_one_left hh.le (by exact_mod_cast hp.2.2)⟩

theorem local_ratio {h : ℝ} (hh : 0 < h) : p.localTime h / h = (p.w:ℝ) :=
  mul_div_cancel_right₀ _ hh.ne'

theorem clock_eq {h : ℝ} (ht : h = 1 / (u.T:ℝ)) :
    (p.clock u:ℝ) = u.time p.n + p.localTime h := by
  simp only [localTime,clock,Units.time,Int.cast_natCast,Rat.cast_div,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_intCast,ht]
  ring

def evaluate (degree : ℕ) (z : Array (Array ℤ)) (d : ℤ) (i : ℕ) : ℚ :=
  rangeSum (degree+1) fun j => p.w^j * ((get (term z j) i:ℚ) / d)

theorem evaluate_eq (degree : ℕ) (z : Array (Array ℤ)) (d : ℤ) (i : ℕ) :
    (p.evaluate degree z d i:ℝ) = ∑ j ∈ Finset.range (degree+1),
      (p.w:ℝ)^j * ((get (term z j) i:ℝ) / d) := by
  simp only [evaluate,rangeSum_eq,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
    Rat.cast_intCast]

end Slice

namespace Archive
variable (a : Archive m u K) (p : Slice)

def velocityAt (i : m.Col) : ℚ :=
  p.evaluate a.settings.degree (a.target.step p.n).V (m.S*a.settings.amp) i.val

def locationAt (i : m.Col) : ℚ :=
  p.evaluate a.settings.degree (a.target.step p.n).D (m.T*m.S*a.settings.amp) i.val

def forceAt (n : ℕ) (i : m.Col) : ℚ :=
  (get (m.beamForce a.target.beam n) i.val:ℚ) / ((m.S*m.L:ℤ):ℚ)

def appliedAt (i : m.Col) : ℚ :=
  a.forceAt p.n i + p.w * (a.forceAt (p.n+1) i - a.forceAt p.n i)

variable (hc : m.check = true)
theorem observed_force (hp : a.Passed N) (i : m.Col) :
    (a.forceAt n i:ℝ) = a.target.beam.force (m.dense hc).mesh n i := by
  rw [forceAt,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,
    ← m.beamForce_eq _ _ hc hp.velocity hp.volume]
  rfl

noncomputable def reconstruction :=
  let r := a.run hc
  r.target.run.path r.step r.order p.n (p.localTime r.step)

theorem observed_velocity (hh : 0 < (a.run hc).step) (i : m.Col) :
    (a.velocityAt p i:ℝ) = (a.reconstruction p hc).2 i := by
  simp only [velocityAt,Slice.evaluate_eq,reconstruction,Program.path,Polynomial.curve,
    Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,p.local_ratio hh]
  rfl

theorem observed_location (hh : 0 < (a.run hc).step) (i : m.Col) :
    (a.locationAt p i:ℝ) = (a.reconstruction p hc).1 i := by
  simp only [locationAt,Slice.evaluate_eq,reconstruction,Program.path,Polynomial.curve,
    Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,p.local_ratio hh]
  rfl

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

namespace Archive
variable (a : Archive m u K) (p : Slice) (hc : m.check = true)

def During (X : Path m.Col) (e : Envelope) : Prop :=
  let z := a.run hc
  let t := p.localTime z.step
  ∀ i : m.Col,
    |(a.velocityAt p i:ℝ) - (X p.n t).2 i| ≤ (e.correctedV:ℝ) ∧
    |(a.locationAt p i:ℝ) - (X p.n t).1 i| ≤ (e.correctedD:ℝ) ∧
    (a.appliedAt p i:ℝ) = z.target.run.applied z.step p.n t i

theorem during (hp : a.Passed N) {X Y : Path m.Col}
    (hz : (a.run hc).Certificate (m.dense hc).mesh N X Y) (ht : p.Good N) :
    a.During p hc X (a.frame (a.timeline N) (p.n+1)).limits := by
  rw [frame_eq]
  intro i
  have hh := (a.run hc).step_pos hz.data
  have hi := p.range hh ht
  have hn : p.n+1 ≤ N := ht.1
  have e := Model.component hc a.settings.bits i (hz.physical.costs _ hn)
  have d := mul_le_mul_of_nonneg_left e
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p.n+1)) hh.le)
  rw [← mul_div_assoc] at d
  simp only [envelope,Rat.cast_mul,a.elapsed hc,a.upper_cost hc,
    a.observed_velocity p hc hh,a.observed_location p hc hh]
  refine ⟨(hz.physical.solution.velocity _ ht.1 _ hi i).trans e,
    (hz.physical.continuous_motion _ ht.1 _ hi i).trans ?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using d
  simp only [appliedAt,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,
    a.observed_force hc hp,Program.applied,Polynomial.affine,hz.data.main.left _ ht.1,
    hz.data.main.right _ ht.1,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    p.local_ratio hh]
  rfl

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

open Set MeasureTheory

theorem shock_mono (r : Ray) {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    r.trueHeat t ≤ r.trueHeat s := by
  rw [r.sweep_integral ht,r.sweep_integral (ht.trans hs)]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Drive.heat_nonneg r.incoming.le) r.moving.le)
  apply mul_le_mul_of_nonneg_left _ r.area
  apply sub_le_sub _ le_rfl
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hs r.moving.le) r.x0) _))

theorem incident_mono {J : Type} [Fintype J] (b : Batch J)
    {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) : b.trueHeat t ≤ b.trueHeat s :=
  Finset.sum_le_sum fun i _ => shock_mono (b.ray i) ht hs

theorem running_range {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
    {h t : ℝ} {F : ℕ → ℝ → Field I} {X : Path I}
    (hx : March g N h F X) (hn : n < N) (ht : t ∈ Icc 0 h) (k : Fin 4) :
    amount g n h k X ≤ running g n h t k X ∧
      running g n h t k X ≤ amount g (n+1) h k X := by
  refine ⟨le_add_of_nonneg_right (dose_nonneg g ht.1 k (X n)),?_⟩
  have hz := trace_continuous (hx.trace n hn)
  have c : ContinuousOn (fun s => g.heat k (X n s).2) (Icc 0 h) :=
    (continuous_heat g k).comp_continuousOn hz.snd
  have i : ContinuousOn (fun s => g.heat k (X n s).2) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact c.mono (Icc_subset_Icc_right ht.2)
  have j : ContinuousOn (fun s => g.heat k (X n s).2) (uIcc t h) := by
    rw [uIcc_of_le ht.2]
    exact c.mono (Icc_subset_Icc_left ht.1)
  rw [running,amount,amount,Finset.sum_range_succ]
  apply add_le_add le_rfl
  unfold dose
  rw [← intervalIntegral.integral_add_adjacent_intervals i.intervalIntegrable j.intervalIntegrable]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg ht.2 fun _ _ => g.heat_nonneg _ _)

theorem tick_bounds (p : Slice) (h : p.Good N) (u : Units) :
    u.time p.n ≤ (p.clock u:ℝ) ∧ (p.clock u:ℝ) ≤ u.time (p.n+1:ℕ) := by
  have hh : (p.w:ℝ) ≤ 1 := by exact_mod_cast h.2.2
  simp only [Units.time,Slice.clock,Rat.cast_div,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_intCast,Int.cast_natCast,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_one]
  exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right (Rat.cast_nonneg.mpr h.2.1))
    u.tpos.le,div_le_div_of_nonneg_right (add_le_add le_rfl hh) u.tpos.le⟩

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

/-- Rational lower and upper endpoints at any time between stored steps. -/
structure Bracket where
  left : ℚ
  right : ℚ

def Bracket.Valid (b : Bracket) (x : ℝ) : Prop :=
  (b.left:ℝ) ≤ x ∧ x ≤ (b.right:ℝ)

def heatBands (bits : ℕ) (lo hi : Readout) (i : Fin 5) : Bracket :=
  let j : Fin 8 := i.castLE (by decide)
  ⟨lo.values j-lo.bars bits j,hi.values j+hi.bars bits j⟩

namespace Archive
variable (a : Archive m u K) (p : Slice) (hc : m.check = true)

noncomputable def between (X : Path m.Col) : HeatLoad :=
  let h := (a.run hc).step
  ⟨(Series.bundle a.target.beam.lines).trueHeat (p.clock u),
    fun k => running (m.dense hc).mesh p.n h (p.localTime h) k X⟩

theorem monotone {X Y : Path m.Col}
    (hz : (a.run hc).Certificate (m.dense hc).mesh N X Y) (ht : p.Good N)
    (i : Fin 5) :
    let x := (a.run hc).exactLedger (m.dense hc).mesh X Y
    (x p.n).values (i.castLE (by decide)) ≤ (a.between p hc X).six (i.castLE (by decide)) ∧
    (a.between p hc X).six (i.castLE (by decide)) ≤ (x (p.n+1)).values (i.castLE (by decide)) := by
  have h := running_range hz.physical.solution.path ht.1 (p.range ((a.run hc).step_pos hz.data) ht)
  have t := tick_bounds p ht u
  have z := u.time_nonneg (Int.natCast_nonneg p.n)
  let r := Series.bundle a.target.beam.lines
  fin_cases i
  · exact ⟨incident_mono r z t.1,incident_mono r (z.trans t.1) t.2⟩
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3

theorem heat_between {X Y : Path m.Col} {lo hi : Frame}
    (hz : (a.run hc).Certificate (m.dense hc).mesh N X Y) (ht : p.Good N)
    (hl : a.Joint hc p.n X Y lo) (hu : a.Joint hc (p.n+1) X Y hi)
    (i : Fin 5) :
    (heatBands a.settings.bits lo.reading hi.reading i).Valid
      ((a.between p hc X).six (i.castLE (by decide))) := by
  have b := a.monotone p hc hz ht i
  let j : Fin 8 := i.castLE (by decide)
  have l := (abs_le.mp (hl.heat.eight j)).1
  have r := (abs_le.mp (hu.heat.eight j)).2
  simp only [Bracket.Valid,heatBands,Rat.cast_sub,Rat.cast_add]
  refine ⟨le_trans ?_ b.1, le_trans b.2 ?_⟩
  · rw [sub_eq_add_neg,add_comm]
    exact le_sub_iff_add_le.mp l
  · exact sub_le_iff_le_add'.mp r

end Archive

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.Slice.range
#print axioms Kasumi.Grid.Integer.Sparse.Slice.local_ratio
#print axioms Kasumi.Grid.Integer.Sparse.Slice.clock_eq
#print axioms Kasumi.Grid.Integer.Sparse.Slice.evaluate_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.observed_force
#print axioms Kasumi.Grid.Integer.Sparse.Archive.observed_velocity
#print axioms Kasumi.Grid.Integer.Sparse.Archive.observed_location
#print axioms Kasumi.Grid.Integer.Sparse.Archive.during
#print axioms Kasumi.Grid.Integer.Sparse.shock_mono
#print axioms Kasumi.Grid.Integer.Sparse.incident_mono
#print axioms Kasumi.Grid.Integer.Sparse.running_range
#print axioms Kasumi.Grid.Integer.Sparse.tick_bounds
#print axioms Kasumi.Grid.Integer.Sparse.Archive.monotone
#print axioms Kasumi.Grid.Integer.Sparse.Archive.heat_between
