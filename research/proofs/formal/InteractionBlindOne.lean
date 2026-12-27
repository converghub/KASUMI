import InteractionBlindResult

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

variable (G : Blind) (s : Instant a) {k m N : ℕ} {v : Channels} {d z : ℝ}

/-- A single pressure is exactly identifiable without gain calibration. -/
theorem singleton_ratio (h : Admits a p) :
    let v := homogeneous a 1 s p
    0 < v.2 ∧ 4*v.1=(p-1)*v.2 := by
  have hp : 0 < p+3 := by linarith only [strong h]
  have hx := sub_pos.mpr (strong h)
  have hl := Buried.lag_pos a s.property.1
  have he : partner p = 4*(p-1)/(p+3) := by
    unfold partner rate
    field_simp
    ring
  simp only [homogeneous,Nat.cast_one,one_mul,he,rate]
  constructor
  · positivity
  ring

theorem silent_reading (he : G.e=0) (hv : v ∈ blindSet G s N) :
    ∃ u ∈ Icc G.low G.high, v=rescale u G.c := by
  obtain ⟨u,hu,hh⟩ := (blind_equiv G s hv.1).mp hv
  rw [he,mul_zero,gap₁] at hh
  have h₁ := abs_nonneg ((rescale u G.c).1-v.1)
  have h₂ := abs_nonneg ((rescale u G.c).2-v.2)
  refine ⟨u,hu,Prod.ext ?_ ?_⟩
  · exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [hh,h₂]) h₁))).symm
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [hh,h₁]) h₂))).symm

def singletonP := 1+4*G.c.1/G.c.2
theorem singleton_inversion (he : G.e=0) (h : Admits a p)
    (hv : homogeneous a 1 s p ∈ blindSet G s 1) :
    0 < G.c.2 ∧ p=singletonP G := by
  obtain ⟨u,hu,hv⟩ := silent_reading G s he hv
  have hp := G.pos.trans_le hu.1
  obtain ⟨hs,hq⟩ := singleton_ratio s h
  rw [hv] at hs hq
  change 0 < u*G.c.2 at hs
  change 4*(u*G.c.1)=(p-1)*(u*G.c.2) at hq
  have hc := pos_of_mul_pos_right hs hp.le
  refine ⟨hc,?_⟩
  rw [singletonP,←sub_eq_iff_eq_add',eq_div_iff hc.ne']
  apply mul_left_cancel₀ hp.ne'
  linarith only [hq]

theorem singleton_set (he : G.e=0) (hv : v ∈ blindSet G s 1) :
    v=homogeneous a 1 s (singletonP G) := by
  obtain ⟨T,hT,rfl⟩ := (train_image s 1).mp hv.1
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp hT
  have hp : Admits a q := T.valid _ (by simp [hq])
  have hh : expected T s = homogeneous a 1 s q := by
    simp [expected,hq,homogeneous,Buried.testSum]
  rw [hh] at hv ⊢
  exact congrArg _ (singleton_inversion G s he hp hv).2

theorem singleton_exact (he : G.e=0) (h : (blindSet G s 1).Nonempty) (H : List ℝ) :
    blindError G s H 1=0 := by
  obtain ⟨v,hv,ev⟩ := (blind_widths G s h).sum.low
  obtain ⟨w,hw,ew⟩ := (blind_widths G s h).sum.high
  have hi : v=w := (singleton_set G s he hv).trans (singleton_set G s he hw).symm
  rw [error_eq G s h (by decide),blindRadius,halfRange,rangeSize,←ew,←ev,hi,
    sub_self,zero_div,mul_zero]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.singleton_ratio
#print axioms Kasumi.Interaction.silent_reading
#print axioms Kasumi.Interaction.singleton_inversion
#print axioms Kasumi.Interaction.singleton_set
#print axioms Kasumi.Interaction.singleton_exact
