import CompactReading

/-! The pressure coordinate test is exact for all finite families and all allowed noise boxes in the model. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan

def limitZ (a : Range) (N : ℕ) (C : Fin m → Channel ℝ) :=
  shrink N (base a) ((point a N C-a.lo)/4)

theorem limit_bounds (hn : 2≤N) (h : Valid C) (a : Range) :
    limitZ a N C ∈ Set.Icc (0:ℝ) (shrink N (base a) (depthOf a)) := by
  have hh := available h hn a
  have hx : 0≤(point a N C-a.lo)/4 := by linarith only [hh.1]
  exact ⟨(range N (floor_pos a) hx).1,(up N (floor_pos a)).monotoneOn
    (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (width_nonneg a))
    (by unfold depthOf;linarith only [hh.2])⟩

theorem back (hB : 0<B) (hu : u∈Set.Ico (0:ℝ) 1) (N : ℕ) : 0≤expand N B u :=
  div_nonneg (mul_nonneg (mul_pos hB (lens_pos N)).le hu.1) (sub_nonneg.mpr hu.2.le)

theorem location (a : Range) (N : ℕ) (hu : u∈Set.Icc (0:ℝ)
    (shrink N (base a) (depthOf a))) :
    Admits a (a.lo+4*expand N (base a) u) := by
  have hv : u∈Set.Ico (0:ℝ) 1 :=
    ⟨hu.1,hu.2.trans_lt (range N (floor_pos a) (width_nonneg a)).2⟩
  have hl := back (floor_pos a) hv N
  have hh := (map_under N (floor_pos a) hv (width_nonneg a)).mpr hu.2
  unfold depthOf at hh
  constructor <;> linarith only [hl,hh]

theorem inside (hn : 2≤N) (h : Valid C) (hu : u∈Set.Icc (0:ℝ)
    (shrink N (base a) (depthOf a))) :
    (∀ i, sense N (C i).degree (C i).shift (expand N (base a) u)≤2*(C i).error)
     ↔ u≤limitZ a N C := by
  have hv : u∈Set.Ico (0:ℝ) 1 :=
    ⟨hu.1,hu.2.trans_lt (range N (floor_pos a) (width_nonneg a)).2⟩
  have hp := available h hn a
  have he := admissible h hn (location a N hu)
  rw [show (a.lo+4*expand N (base a) u-a.lo)/4=expand N (base a) u by ring] at he
  rw [←he,limitZ,←map_under N (floor_pos a) hv (by linarith only [hp.1] :
    0≤(point a N C-a.lo)/4)]
  constructor <;> intro hh <;> linarith only [hh]

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.limit_bounds
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.back
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.location
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.inside
