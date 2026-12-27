import FanReport

/-! For every compatible train the rational report has separate shock and drag radii, an exact signed spatial, time and iteration error, and one conservative simultaneous radius. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train)
open BuriedFV (Components Within QTerms asTerms qSteps)
open PressureScan (Data On T readQ course Accepted realRow)
variable {a : Range} (o : Data) (steps : List ℚ) (η : ℚ)
variable (α Λ : ℚ) (m : Option ℕ)

open PressureScan (certify rad)
open Cut (mid)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (hΛ : (Λ:ℝ)=∑ i,L i)
variable (h : Accepted o steps (η/2) a)

variable (D B z : ℝ)
def compatible (o : Data) (α : ℚ) (S : Train a) :=
  fits D B z α S o.n o.s o.ε (realRow o.raw)
variable {S : Train a} (hf : compatible D B z o α S)

structure Encloses (r : Certificate) (x : Components) : Prop where
  compression : |x.compression-↑r.estimates.compression| ≤ (r.simultaneous:ℝ)
  shock : |x.shock-↑r.estimates.shock| ≤ (r.shockRadius:ℝ)
  friction : |x.friction-↑r.estimates.friction| ≤ (r.frictionRadius:ℝ)
  space : x.space=(r.estimates.space:ℝ)
  time : x.time=(r.estimates.time:ℝ)
  iterate : x.iterate=(r.estimates.iterate:ℝ)

theorem enclose_uniform {r : Certificate} {x : Components} (h : Encloses r x)
    (he : r.simultaneous=r.shockRadius+r.frictionRadius) :
    Within r.simultaneous x (asTerms r.estimates) := by
  have hs := (abs_nonneg _).trans h.shock
  have hf := (abs_nonneg _).trans h.friction
  have hv : (r.simultaneous:ℝ)= (r.shockRadius:ℝ)+(r.frictionRadius:ℝ) := by exact_mod_cast he
  refine ⟨h.compression,h.shock.trans (by linarith only [hv,hf]),
    h.friction.trans (by linarith only [hs,hv]),?_,?_,?_⟩ <;>
    simp only [asTerms,h.space,h.time,h.iterate,sub_self,abs_zero] <;>
    linarith only [hv,hs,hf]

include h hf
theorem shock_error :
    |readShock D B z α L hL S (grid steps).sum-↑(mid (certify o (η/2)):ℚ)| ≤
      (rad (certify o (η/2)):ℝ) := by
  rw [shock_link _ _ _ _ _ _ _ _ (end_time (accepted_grid o steps η h))]
  exact PressureScan.shock_checked o steps _ h D (fun _ => z) 0 α L hL
    ((raw_iff D B z α S h.sample.1).mp hf)

theorem friction_error :
    |readDrag D B z α S (grid steps).sum-(qDrag o η:ℝ)| ≤ (qRemainder o η:ℝ) := by
  have hf' : fits D B z α S o.n o.s o.ε (realRow o.raw) := hf
  rw [measured_drag _ _ _ _ _ (end_time (accepted_grid o steps η h)),hf'.1,
    ←raw_first D B z α S h.length h.sample.1 hf',accepted_sum o steps η h]
  exact drag_rational o η h.model (accepted_time o steps η h)

include hΛ
theorem bound :
    Encloses (report o steps η α Λ m)
      (actual D B z α L hL S (constantPolicy m) (grid steps)) := by
  let r := report o steps η α Λ m
  have hf' : fits D B z α S o.n o.s o.ε (realRow o.raw) := hf
  have hg := accepted_grid o steps η h
  have hs := shock_error o steps η α L hL h D B z hf
  have hd := friction_error o steps η α h D B z hf
  have he : asTerms r.estimates=assemble a α L (constantPolicy m) (grid steps) S.points.length
      (Buried.powers S.points 1) ↑(mid (certify o (η/2)):ℚ) (qDrag o η) := by
    rw [hf'.1,←raw_first D B z α S h.length h.sample.1 hf']
    exact qAssemble_cast o steps η α Λ m L hΛ h _ _
  refine ⟨?_,hs,hd,?_,?_,?_⟩
  · change |(actual D B z α L hL S (constantPolicy m) (grid steps)).compression-
      (asTerms r.estimates).compression| ≤ ((rad (certify o (η/2))+qRemainder o η:ℚ):ℝ)
    rw [he,recover_terms _ _ _ _ _ _ _ _ hg,complete,
      ←measured_drag D B z α S (end_time hg),Rat.cast_add]
    simp only [assemble]
    rw [abs_le] at hs hd ⊢
    constructor <;> linarith only [hs.1,hs.2,hd.1,hd.2]
  · change _ = (asTerms r.estimates).space
    rw [he,recover_terms _ _ _ _ _ _ _ _ hg];rfl
  · change _ = (asTerms r.estimates).time
    rw [he,recover_terms _ _ _ _ _ _ _ _ hg];rfl
  change _ = (asTerms r.estimates).iterate
  rw [he,recover_terms _ _ _ _ _ _ _ _ hg];rfl

end Kasumi.Fan
#print axioms Kasumi.Fan.enclose_uniform
#print axioms Kasumi.Fan.shock_error
#print axioms Kasumi.Fan.friction_error
#print axioms Kasumi.Fan.bound
