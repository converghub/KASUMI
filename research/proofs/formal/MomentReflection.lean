import MomentSmoothSharp

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def flip (a : Range) (p : ℝ) := a.lo+a.hi-p
def reflected (S : Train a) : Train a where
  points := S.points.map (flip a)
  valid := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl,hh⟩ := S.valid p hp
    unfold flip
    exact ⟨by linarith only [hh],by linarith only [hl]⟩

theorem flip_power (S : Train a) (k : ℕ) :
    powers (reflected S).points k=negatives (relocated S.points (a.lo+a.hi)) k := by
  rw [same_polynomial,mixedPower,powers,testSum,testSum,reflected,List.map_map]
  simp only [Function.comp_def,flip,pow_zero,one_mul]

theorem flip_mean (hn : 0<S.points.length) :
    mean (reflected S)=flip a (mean S) := by
  have h : (S.points.length:ℝ)≠0 := by positivity
  rw [mean,flip_power,at_one]
  simp only [flip,mean,reflected,List.length_map]
  field_simp
  ring

theorem flip_pair (hp : Pair N S T) : Pair N (reflected S) (reflected T) :=
  ⟨by simp [reflected,hp.left],by simp [reflected,hp.right],fun k hk => by
    rw [flip_power,flip_power]
    by_cases hz : N=0
    · subst N
      simp [Nat.sub_eq_zero_of_le,show k=0 by omega,negatives,test_constant,relocated,
        hp.left,hp.right]
    exact shifted_match hp _ k (by omega)⟩

theorem flip_gap (hp : Pair N S T) :
    lastGap N (reflected S) (reflected T)=orientation S T N := by
  rw [lastGap,flip_power,flip_power,shifted_sign hp,orientation]

theorem split_kernel (a : Range) (x p : ℝ) (hn : 0<N) :
    hinge x N p+(-1:ℝ)^N*hinge (flip a x) N (flip a p)=(x-p)^N := by
  have he : flip a x-flip a p=p-x := by unfold flip;ring
  rw [hinge,hinge,he]
  rcases le_total p x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),zero_pow hn.ne',
      mul_zero,add_zero]
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_pow hn.ne',
    zero_add,←mul_pow,show (-1:ℝ)*(p-x)=x-p by ring]

theorem half_lines (S : Train a) (x : ℝ) (hn : 0<N) :
    testSum S.points (hinge x N)+(-1:ℝ)^N*testSum (reflected S).points (hinge (flip a x) N)=
      negatives (relocated S.points x) N := by
  have hh : testSum (reflected S).points (hinge (flip a x) N)=
      testSum S.points (fun p => hinge (flip a x) N (flip a p)) := by
    simp only [testSum,reflected,List.map_map,Function.comp_def]
  rw [hh,←test_scale,←test_add,same_polynomial,mixedPower]
  simp only [split_kernel a _ _ hn,pow_zero,one_mul]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.flip_power
#print axioms Kasumi.Buried.Moment.flip_mean
#print axioms Kasumi.Buried.Moment.flip_pair
#print axioms Kasumi.Buried.Moment.flip_gap
#print axioms Kasumi.Buried.Moment.split_kernel
#print axioms Kasumi.Buried.Moment.half_lines
