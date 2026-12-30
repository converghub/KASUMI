import ImpactGridBoxRelative

/-!
End-to-end enclosures for the stopped comparator. The public computations
are factors, increment and output. On every valid duration, scheduled and
scheduled_case give a common absolute tolerance at a computable working
precision. The symbolic damping factor accepts a relative target on the
same domain. At 640 bits the additional bounds below use the measurement
ranges.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

structure Accurate (d : Grid) (s : Factors) : Prop where
  cut : width s.cut ≤ 1/10^142 * s.cut.lo
  exact : width s.exact ≤ 1/10^141 * s.exact.lo
  gain : width s.gain ≤ 1/10^141 * s.gain.lo
  speed : width s.speed ≤ 1/10^115 * s.speed.lo
  damping : width s.damping ≤ 1/10^96 * -s.damping.hi
  net : width s.net ≤ 1/10^140
  active : 2 ≤ d.j → width s.net ≤ 1/10^115 * s.net.lo
  frozen : d.j = 0 → width s.net ≤ 1/10^142 * -s.net.hi

theorem factors_accurate {s : Factors} (r : Operating p T d)
    (he : factors p T d = some s) : Accurate d s := by
  rw [factors_some p (duration_pos r) r.upper d,Option.some.injEq] at he
  subst s
  exact ⟨cut_relative r,exact_relative r,gain_relative r,time_relative r,
    damping_relative r,net_width r,net_relative r,frozen_relative r⟩

theorem certified (r : Operating p T d) (U C ν k : ℚ) :
    (∃ s, factors p T d = some s ∧ Covers T d s ∧ Signed d s ∧ Accurate d s) ∧
    (∃ y, increment p T U C ν k d = some y ∧
      Holds y (SurveyApp.forwardIncrements T U C ν k d) ∧ width y ≤ |U| * (1/10^140)) := by
  have ht := duration_pos r
  obtain ⟨s,hs,hc,hp⟩ := total_factors p ht r.upper d
  have he := increment_some p ht r.upper U C ν k d
  exact ⟨⟨s,hs,hc,hp,factors_accurate r hs⟩,⟨_,he,increment_holds ht r.upper he,increment_width r he⟩⟩

theorem certified_case {z : Atlas.Rail.AppMaterial.Inputs} (e : Atlas.Rail.AppMaterial.Legal z)
    (r : Operating p z.duration d) :
    ∃ s y, factors p z.duration d = some s ∧ output p z d = some y ∧
      Covers z.duration d s ∧ Signed d s ∧ Accurate d s ∧
      Holds y (SurveyApp.output e d) ∧ width y ≤ |kinetic z| * (1/10^140) := by
  obtain ⟨⟨s,hs,hc,hp,ha⟩,⟨y,hy,_,hw⟩⟩ :=
    certified r (kinetic z) (loading z) z.nu z.stiffness
  exact ⟨s,y,hs,hy,hc,hp,ha,output_holds e r.upper hy,hw⟩

def commonBits (ε η T U : ℚ) (d : Grid) :=
  max (requiredBits ε T U d) (relativeBits η T d)

theorem certified_grid {ε η U : ℚ} (hε : 0 < ε) (hη : 0 < η) (ht : 0 < T)
    (hu : T ≤ 100) (hp : commonBits ε η T U d ≤ p) (C ν k : ℚ) :
    ∃ s y, factors p T d = some s ∧ increment p T U C ν k d = some y ∧
      Covers T d s ∧ Signed d s ∧ Uniform ε s ∧
      Holds y (SurveyApp.forwardIncrements T U C ν k d) ∧ width y ≤ ε ∧
      let a := expanded (factoredDamping p T d)
      Holds a (damping (meshStep T d.n) d.n d.j) ∧ a.hi < 0 ∧ width a ≤ η * -a.hi := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp hp
  obtain ⟨⟨s,hs,hc,hr,hf⟩,⟨y,hy,hn,hw⟩⟩ := scheduled hε ht hu ha C ν k
  exact ⟨s,y,hs,hy,hc,hr,hf,hn,hw,factored_relative hη ht hu hb⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.factors_accurate
#print axioms Kasumi.Impact.Port.GridBox.certified
#print axioms Kasumi.Impact.Port.GridBox.certified_case
#print axioms Kasumi.Impact.Port.GridBox.certified_grid
