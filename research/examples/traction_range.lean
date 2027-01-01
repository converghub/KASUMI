import traction_witness

/-! Exact intervals over the observation class. The realizing fields are
initial velocities. No time evolution is postulated or constructed by
this interpolation result. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

def attainable (r : Reading) (p : Vec) (s : ℝ) : Prop :=
  ∃ u : Vec → Vec, ContDiff ℝ 1 u ∧ r.Fits p u ∧ spatial u p 0 1 + spatial u p 1 0 = s

def Reading.upperBound (r : Reading) := (|r.increment| + r.allowance) / r.h

variable {r : Reading}

theorem attainable_iff (p : Vec) (hh : 0 < r.h) (he : 0 ≤ r.epsilon)
    (hx : 0 ≤ r.Kx) (hy : 0 ≤ r.Ky) (s : ℝ) :
    attainable r p s ↔ |r.increment - r.h*s| ≤ r.allowance := by
  constructor
  · rintro ⟨u,hu,hf,rfl⟩
    exact reading_error hu hf
  · intro hs
    obtain ⟨z,hz,hze⟩ : ∃ z : ℝ, |z| ≤ 1 ∧ z*r.allowance = r.increment - r.h*s := by
      rcases (le_trans (abs_nonneg _) hs).eq_or_lt with hr|hr
      · exact ⟨0,by norm_num,by rw [zero_mul,← abs_nonpos_iff.mp (hs.trans hr.ge)]⟩
      · refine ⟨(r.increment - r.h*s) / r.allowance,?_,div_mul_cancel₀ _ hr.ne'⟩
        rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
        exact hs
    obtain ⟨u,hu,hf,hg⟩ := realize r p hh he hx hy z hz
    refine ⟨u,hu,hf,mul_left_cancel₀ hh.ne' ?_⟩
    rw [hg,hze,sub_sub_cancel]

theorem signed_range (p : Vec) (hh : 0 < r.h) (he : 0 ≤ r.epsilon)
    (hx : 0 ≤ r.Kx) (hy : 0 ≤ r.Ky) :
    {s | attainable r p s} =
      Icc ((r.increment - r.allowance)/r.h) ((r.increment + r.allowance)/r.h) := by
  ext s
  rw [mem_setOf_eq,attainable_iff p hh he hx hy,abs_le,mem_Icc,div_le_iff₀ hh,
    le_div_iff₀ hh,mul_comm r.h]
  constructor <;> intro h <;> constructor <;> linarith only [h]

theorem absolute_range (p : Vec) (hh : 0 < r.h) (he : 0 ≤ r.epsilon)
    (hx : 0 ≤ r.Kx) (hy : 0 ≤ r.Ky) :
    {a | ∃ s : ℝ, attainable r p s ∧ |s| = a} = Icc r.lowerBound r.upperBound := by
  ext a
  rw [mem_setOf_eq,mem_Icc]
  constructor
  · rintro ⟨s,⟨u,hu,hf,rfl⟩,rfl⟩
    refine ⟨reading_lower hu hf,?_⟩
    have hl := abs_le.mp (reading_error hu hf)
    rw [Reading.upperBound,le_div_iff₀ hh,mul_comm,← abs_of_pos hh,← abs_mul,abs_le]
    constructor <;> linarith only [hl,le_abs_self r.increment,neg_le_abs r.increment]
  · rintro ⟨hl,hu⟩
    rw [Reading.lowerBound,max_le_iff,Reading.excess,div_le_iff₀ hh] at hl
    rw [Reading.upperBound,le_div_iff₀ hh] at hu
    rcases le_total 0 r.increment with hp|hp
    · rw [abs_of_nonneg hp] at hl hu
      refine ⟨a,(attainable_iff p hh he hx hy _).mpr ?_,abs_of_nonneg hl.1⟩
      rw [abs_le,mul_comm r.h]
      constructor <;> linarith only [hl.2,hu]
    · rw [abs_of_nonpos hp] at hl hu
      refine ⟨-a,(attainable_iff p hh he hx hy _).mpr ?_,by rw [abs_neg,abs_of_nonneg hl.1]⟩
      rw [abs_le,mul_neg,mul_comm r.h]
      constructor <;> linarith only [hl.2,hu]

theorem sample_range :
    {s | attainable sample 0 s} = Icc (31/32) (41/32) := by
  rw [signed_range 0 (by norm_num [sample]) (by norm_num [sample])
    (by norm_num [sample]) (by norm_num [sample]),sample_values.1,sample_values.2.1]
  norm_num [sample]

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.attainable_iff
#print axioms Kasumi.FreeBoundary.Traction.signed_range
#print axioms Kasumi.FreeBoundary.Traction.absolute_range
#print axioms Kasumi.FreeBoundary.Traction.sample_range
