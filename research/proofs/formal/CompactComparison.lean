import CompactSteps

/-! The mapped heat interval contains the exact optimal six-output radius, uniformly in every shift and degree. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan

theorem height (hn : 2≤N) (hu : u∈Set.Icc (0:ℝ) (shrink N (base a) (depthOf a)))
    (t : ℝ) :
    level N (base a) t u=32*t*axis a N (a.lo+4*expand N (base a) u) := by
  rw [level,axis,cutoff_value hn (location a N hu)]
  ring_nf

theorem optimal (hn : 2≤N) (h : Valid C) (a : Range) (t : ℝ) :
    level N (base a) t (limitZ a N C)=radius a N C t := by
  have hp := available h hn a
  rw [height hn (limit_bounds hn h a),limitZ,to_depth N (floor_pos a) (by
    linarith only [hp.1] : 0≤(point a N C-a.lo)/4),scaled]
  ring_nf

theorem rise (hB : 0<B) (N : ℕ) :
    StrictMonoOn (expand N B) (Set.Ico (0:ℝ) 1) := by
  intro x hx y hy h
  apply ((up N hB).lt_iff_lt (Set.mem_Ici.mpr (back hB hx N))
    (Set.mem_Ici.mpr (back hB hy N))).mp
  rwa [to_unit N hB hx.2,to_unit N hB hy.2]

theorem ordered (hn : 2≤N) (ht : 0≤t) (a : Range) :
    MonotoneOn (level N (base a) t) (Set.Icc (0:ℝ) (shrink N (base a) (depthOf a))) := by
  intro x hx y hy h
  have hs := (range N (floor_pos a) (width_nonneg a)).2
  have hh := (rise (floor_pos a) N).monotoneOn
    ⟨hx.1,hx.2.trans_lt hs⟩ ⟨hy.1,hy.2.trans_lt hs⟩ h
  rw [height hn hx,height hn hy]
  exact mul_le_mul_of_nonneg_left ((growing hn a).monotoneOn (location a N hx)
    (location a N hy) (by linarith only [hh])) (by positivity)

theorem width (hn : 2≤N) (ht : 0≤t) (hB : 0<B)
    (hx : x∈Set.Ico (0:ℝ) 1) (hy : y∈Set.Ico (0:ℝ) 1) (h : x≤y) :
    level N B t y-level N B t x ≤ 32*t*(10/7*(y-x)/B) := by
  have he := distance (by omega : 0<N) hB (back hB hx N) ((rise hB N).monotoneOn hx hy h)
  rw [to_unit _ hB hx.2,to_unit _ hB hy.2] at he
  rw [level,level,←mul_sub]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.height
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.optimal
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.rise
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.ordered
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.width
