import CompactFactors

/-! A rational order-preserving change of variables for every depth. Even an unbounded pressure interval fits within unit width. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}

def shrink {R : Type} [_root_.Field R] (N : ℕ) (B d : R) := d/(d+B*lens N)
def expand {R : Type} [_root_.Field R] (N : ℕ) (B w : R) := B*lens N*w/(1-w)

theorem range (N : ℕ) (hB : 0<B) (hx : 0≤x) :
    shrink N B x ∈Set.Ico 0 1 := by
  have hc := lens_pos N
  rw [shrink]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))⟩

theorem up (N : ℕ) (hB : 0<B) : StrictMonoOn (shrink N B) (Ici 0) := by
  intro x hx y hy hh
  have hc := lens_pos N
  rw [Set.mem_Ici] at hx hy
  rw [shrink,shrink,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hh (mul_pos hB hc)]

theorem to_depth (N : ℕ) (hB : 0<B) (hx : 0≤x) :
    expand N B (shrink N B x)=x := by
  have hc := lens_pos N
  have hh : 0<x+B*lens N := by positivity
  rw [expand,shrink]
  field_simp

theorem to_unit (N : ℕ) (hB : 0<B) (hx : x<1) :
    shrink N B (expand N B x)=x := by
  have hc := lens_pos N
  have hh := sub_pos.mpr hx
  rw [shrink,expand]
  rw [show B*lens N*x/(1-x)+B*lens N=B*lens N/(1-x) by field_simp;ring]
  field_simp

theorem map_under (N : ℕ) (hB : 0<B) (hu : u∈Set.Ico (0:ℝ) 1) (hx : 0≤x) :
    expand N B u≤x ↔ u≤shrink N B x := by
  have hs : 0≤expand N B u := div_nonneg (mul_nonneg (mul_pos hB (lens_pos N)).le hu.1)
    (sub_nonneg.mpr hu.2.le)
  rw [←(up N hB).le_iff_le (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr hx),to_unit N hB hu.2]

theorem nonzero (N : ℕ) (hx : x≠0) (B : ℝ) :
    shrink N B x=1/(1+lens N*(B/x)) := by
  rw [shrink,←mul_div_assoc,one_add_div hx]
  field_simp;ring

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.range
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.up
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.to_depth
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.to_unit
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.map_under
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.nonzero
