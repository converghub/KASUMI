import onset_slab
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
Any sequence computed from the common initial and wall data, aggregate
currents and all tested ledgers must miss an admissible state. On each
chosen side of a moving shock the same state fails in every neighbourhood,
even for convergence in measure. The state can depend on side, channel
and algorithm. No measurability of the guesses is needed for the lower
bound, which uses outer measure.
-/
noncomputable section
namespace Kasumi.Onset.Barrier
open General Coupled MeasureTheory Set Filter
open scoped ENNReal

/-- A single prediction misses at least half of a fixed set. -/
def Miss (D : Set X) (ε : ℝ) (f u : Scalar) :=
  volume D / 2 ≤ volume {x ∈ D | ε ≤ dist (f x) (u x)}

variable {D W : Set X} {ε δ : ℝ} {u v : Scalar}

theorem miss_mono (h : ε ≤ δ) {g : Scalar} (hg : Miss D δ g u) : Miss D ε g u :=
  hg.trans (measure_mono fun _ hx => ⟨hx.1,h.trans hx.2⟩)

theorem split (h : ∀ x ∈ D, ε + ε < dist (u x) (v x)) (g : Scalar) :
    Miss D ε g u ∨ Miss D ε g v := by
  let A := {x ∈ D | ε ≤ dist (g x) (u x)}
  let B := {x ∈ D | ε ≤ dist (g x) (v x)}
  have cover : D ⊆ A ∪ B := by
    intro x hx
    by_cases he : ε ≤ dist (g x) (u x)
    · exact Or.inl ⟨hx,he⟩
    refine Or.inr ⟨hx,?_⟩
    have he' := (h x hx).trans_le (dist_triangle_left _ _ (g x))
    exact le_of_not_gt (fun h' => (not_le.mpr he') (add_le_add (le_of_not_ge he) h'.le))
  have le := (measure_mono cover).trans (measure_union_le (μ := volume) A B)
  rcases le_total (volume A) (volume B) with e|e
  · right
    apply (ENNReal.div_le_iff (by norm_num) (ENNReal.ofNat_ne_top (n := 2))).mpr
    rw [mul_two]
    exact le.trans (add_le_add_right e _)
  left
  apply (ENNReal.div_le_iff (by norm_num) (ENNReal.ofNat_ne_top (n := 2))).mpr
  rw [mul_two]
  exact le.trans (add_le_add_left e _)

theorem repeatedly (h : ∀ x ∈ D, ε + ε < dist (u x) (v x)) (f : ℕ → Scalar) :
    (∃ᶠ n in atTop, Miss D ε (f n) u) ∨ (∃ᶠ n in atTop, Miss D ε (f n) v) :=
  frequently_or_distrib.mp (Eventually.of_forall fun n => split h (f n)).frequently

/-- One positive volume lower bound holds for arbitrarily late predictions. -/
def Recurrent (W : Set X) (ε : ℝ) (f : ℕ → Scalar) (u : Scalar) :=
  ∃ D ⊆ W, 0 < volume D ∧ volume D < ⊤ ∧ ∃ᶠ n in atTop, Miss D ε (f n) u

theorem divergent {f : ℕ → Scalar} (h : Recurrent W ε f u) (hw : MeasurableSet W)
    (he : 0 < ε) : ¬ TendstoInMeasure (volume.restrict W) f atTop u := by
  rintro hc
  obtain ⟨S,hs,hp,_,hm⟩ := h
  have hd := (hc ε he).eventually_lt_const (ENNReal.div_pos hp.ne' (ENNReal.ofNat_ne_top (n := 2)))
  obtain ⟨n,hn,hlt⟩ := (hm.and_eventually hd).exists
  rw [Measure.restrict_apply' hw] at hlt
  exact (not_le.mpr hlt) (hn.trans (measure_mono fun _ hx => ⟨hx.2,hs hx.1⟩))

inductive Reading
  | liquidEnergy | solidEnergy | liquidPower | solidPower

def value (c : Bool) (z : Active.Mixed) : Reading → Scalar
  | .liquidEnergy => (z.field c liquid).e
  | .solidEnergy => (z.field c solid).e
  | .liquidPower => fun x => z.input c x liquid
  | .solidPower => fun x => z.input c x solid

def tolerance (e : ℝ) : Reading → ℝ
  | .liquidEnergy | .solidEnergy => e
  | .liquidPower | .solidPower => e+e

theorem tolerance_pos (he : 0 < ε) (r : Reading) : 0 < tolerance ε r := by
  cases r <;> first | exact he | exact add_pos he he

theorem tolerance_mono (he : ε ≤ δ) (r : Reading) : tolerance ε r ≤ tolerance δ r := by
  cases r <;> first | exact he | exact add_le_add he he

variable (q : Shock.Strength) (M Y Z b a : ℝ)

/-- The same solver inputs even if every tested heat ledger is available. -/
structure Evidence (z y : Active.Mixed) : Prop where
  data : Same q M b z y
  aggregate : z.snapshot = y.snapshot
  ledger : ∀ φ, Test univ φ → ∀ d, z.eight φ d = y.eight φ d

/-- One pair works for both sides and all channels. D depends on the
neighbourhood, side and tolerance, and is independent of the predictions. -/
structure Pair (z y : Active.Mixed) : Prop where
  first : Closed q M Y Z b a 0 z
  second : Closed q M Y Z b a 0 y
  common : Evidence q M b z y
  different : z ≠ y
  active : ∃ φ, Test univ φ ∧ φ (Shock.event q M 1) = 1 ∧
    ∀ d i, General.physical i → 0 < z.eight φ d i
  gap : ∀ c, ∀ e ∈ Ioo (0:ℝ) (1/128), ∀ s : Set X, IsOpen s → Shock.event q M 1 ∈ s →
    ∃ D ⊆ s ∩ flank q M Y Z b a c, 0 < volume D ∧ volume D < ⊤ ∧
      ∀ r x, x ∈ D → tolerance e r + tolerance e r <
        dist (value c z r x) (value c y r x)

variable {b a}

theorem pair_exists (hb : 0 < b) (ha : 0 ≤ a) :
    ∃ z y, Pair q M Y Z b a z y := by
  obtain ⟨z,y,hz,hy,hs,hd,hg,hw,hp⟩ := obstruction q M Y Z hb ha
  obtain ⟨φ,ht,hφ⟩ := hw
  refine ⟨z,y,hz,hy,⟨hs,(hg φ ht).1,fun ψ hψ => (hg ψ hψ).2⟩,hd,⟨φ,ht,hφ⟩,?_⟩
  intro c e he s ho hx
  have h₁ : e+e < 1/64 := by linarith [he.2]
  have h₂ : (e+e)+(e+e) < 1/32 := by linarith [he.2]
  have pos := hp c _ h₁ _ h₂ (s ∩ Metric.ball (Shock.event q M 1) 1)
    (ho.inter Metric.isOpen_ball) ⟨hx,Metric.mem_ball_self zero_lt_one⟩
  refine ⟨_,fun _ h => ⟨h.1.1.1,h.1.2⟩,pos,?_,?_⟩
  · exact (measure_mono fun _ h => h.1.1.2).trans_lt measure_ball_lt_top
  intro r x h
  obtain ⟨_,el,es,pl,ps⟩ := h
  cases r
  · rw [Real.dist_eq]
    exact el.trans_le (le_abs_self _)
  · rw [dist_comm,Real.dist_eq]
    exact es.trans_le (le_abs_self _)
  · rw [Real.dist_eq]
    exact pl.trans_le (le_abs_self _)
  · rw [dist_comm,Real.dist_eq]
    exact ps.trans_le (le_abs_self _)

variable {q M Y Z} {z y : Active.Mixed}

/-- Once a side and a reading are chosen the same alternative fails
at every tolerance below the threshold and on every open neighbourhood. -/
def LocalFailure (q : Shock.Strength) (M Y Z b a : ℝ) (c : Bool) (r : Reading)
    (f : ℕ → Scalar) (z : Active.Mixed) :=
  ∀ e ∈ Ioo (0:ℝ) (1/128), ∀ s : Set X, IsOpen s → Shock.event q M 1 ∈ s →
    Recurrent (s ∩ flank q M Y Z b a c) (tolerance e r) f (value c z r)

theorem fixed_alternative (h : Pair q M Y Z b a z y) (c : Bool) (r : Reading)
    (f : ℕ → Scalar) :
    LocalFailure q M Y Z b a c r f z ∨ LocalFailure q M Y Z b a c r f y := by
  by_cases hz : LocalFailure q M Y Z b a c r f z
  · exact Or.inl hz
  right
  unfold LocalFailure at hz
  push_neg at hz
  obtain ⟨d,hd,t,ht,htx,hz⟩ := hz
  intro e he s hs hsx
  have hm : max d e ∈ Ioo (0:ℝ) (1/128) :=
    ⟨hd.1.trans_le (le_max_left _ _),max_lt hd.2 he.2⟩
  obtain ⟨S,hS,hp,hf,hg⟩ := h.gap c _ hm (t ∩ s) (ht.inter hs) ⟨htx,hsx⟩
  rcases repeatedly (hg r) f with h₁|h₂
  · apply False.elim
    apply hz
    exact ⟨S,fun _ hx => ⟨(hS hx).1.1,(hS hx).2⟩,hp,hf,
      h₁.mono fun _ hn => miss_mono (tolerance_mono (le_max_left _ _) r) hn⟩
  exact ⟨S,fun _ hx => ⟨(hS hx).1.2,(hS hx).2⟩,hp,hf,
    h₂.mono fun _ hn => miss_mono (tolerance_mono (le_max_right _ _) r) hn⟩

/-- A solver whose outputs are determined by the stated data, including
all tested ledgers, cannot converge in measure for every admissible state.
A separate observation such as final entropy need not satisfy 'same'. -/
theorem no_recovery (q : Shock.Strength) (M Y Z : ℝ) (hb : 0 < b) (ha : 0 ≤ a)
    (c : Bool) (r : Reading) (solve : Active.Mixed → ℕ → Scalar)
    (same : ∀ z y, Evidence q M b z y → solve z = solve y) :
    ∃ z, Closed q M Y Z b a 0 z ∧
      LocalFailure q M Y Z b a c r (solve z) z ∧
      ∀ s : Set X, IsOpen s → Shock.event q M 1 ∈ s →
        ¬ TendstoInMeasure (volume.restrict (s ∩ flank q M Y Z b a c))
          (solve z) atTop (value c z r) := by
  obtain ⟨z,y,h⟩ := pair_exists q M Y Z hb ha
  have bad : ∃ u, Closed q M Y Z b a 0 u ∧ LocalFailure q M Y Z b a c r (solve u) u := by
    rcases fixed_alternative h c r (solve z) with hz|hy
    · exact ⟨z,h.first,hz⟩
    rw [same z y h.common] at hy
    exact ⟨y,h.second,hy⟩
  obtain ⟨u,hu,hl⟩ := bad
  refine ⟨u,hu,hl,fun s hs hx => ?_⟩
  have he : (1:ℝ)/256 ∈ Ioo (0:ℝ) (1/128) := by constructor <;> norm_num
  exact divergent (hl _ he s hs hx) (hs.inter (open_flank q M Y Z b a c)).measurableSet
    (tolerance_pos he.1 r)

end Kasumi.Onset.Barrier
end

#print axioms Kasumi.Onset.Barrier.miss_mono
#print axioms Kasumi.Onset.Barrier.split
#print axioms Kasumi.Onset.Barrier.repeatedly
#print axioms Kasumi.Onset.Barrier.divergent
#print axioms Kasumi.Onset.Barrier.tolerance_pos
#print axioms Kasumi.Onset.Barrier.tolerance_mono
#print axioms Kasumi.Onset.Barrier.pair_exists
#print axioms Kasumi.Onset.Barrier.fixed_alternative
#print axioms Kasumi.Onset.Barrier.no_recovery
