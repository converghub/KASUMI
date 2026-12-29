import ImpactCylinderRimInverse

/-! All subarc energy samples under the same absolute error allowance. A
common zero record for opposite velocities bounds any reconstruction,
including those granted all subarcs simultaneously. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

variable {r c v} {T a b ε : ℝ}

theorem signal (h : Band c a b) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (v : Vec) : stream r f c v T a b =
      4*T*Rim.gap c * ((b-a)*v 1 + (root c b - root c a)*v 2) := by
  rw [stream,(net_transfer f v h hT ht).2.2,bandWork]
  ring

theorem band_gains (h : Band c a b) (hT : 0 < T) :
    |4*T*Rim.gap c*(b-a)| ≤ 2 * mainGain c T ∧
    |4*T*Rim.gap c*(root c b - root c a)| ≤ sideGain c T := by
  have hp : 0 < 4*T*Rim.gap c := mul_pos (by positivity) (Rim.gap_pos c)
  have ha : |a| ≤ c.R/2 := abs_le.mpr ⟨h.left,h.ordered.le.trans h.right⟩
  have hb : |b| ≤ c.R/2 := abs_le.mpr ⟨h.left.trans h.ordered.le,h.right⟩
  constructor
  · have he : 2 * mainGain c T = 4*T*Rim.gap c*c.R := by
      have hr := c.radius
      unfold mainGain Rim.gap
      field_simp
      ring
    rw [he,abs_mul,abs_of_pos hp,abs_of_pos (sub_pos.mpr h.ordered)]
    exact mul_le_mul_of_nonneg_left (by linarith [h.left,h.right]) hp.le
  rw [sideGain,abs_mul,abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [abs_le]
  constructor <;> linarith [root_lower c ha,root_lower c hb,root_upper c a,root_upper c b]

theorem unseen_vertical (c : Arc) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    {s : ℝ} (hs : |s| ≤ ε / (2*mainGain c T)) :
    close c ε 0 (stream r f c ![0,s,0] T) := by
  intro a b h
  have hp := (gains c hT).1.trans (gains c hT).2
  rw [Pi.zero_apply,Pi.zero_apply,zero_sub,abs_neg,signal f h hT ht]
  change |4*T*Rim.gap c * ((b-a)*s + _ * 0)| ≤ _
  rw [mul_zero,add_zero,← mul_assoc,abs_mul]
  exact (mul_le_mul_of_nonneg_right (band_gains h hT).1 (abs_nonneg _)).trans
    ((le_div_iff₀' (by positivity : 0 < 2 * mainGain c T)).mp hs)

theorem unseen_lateral (c : Arc) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    {s : ℝ} (hs : |s| ≤ ε / sideGain c T) :
    close c ε 0 (stream r f c ![0,0,s] T) := by
  intro a b h
  rw [Pi.zero_apply,Pi.zero_apply,zero_sub,abs_neg,signal f h hT ht]
  change |4*T*Rim.gap c * ((b-a)*0 + _ * s)| ≤ _
  rw [mul_zero,zero_add,← mul_assoc,abs_mul]
  exact (mul_le_mul_of_nonneg_right (band_gains h hT).2 (abs_nonneg _)).trans
    ((le_div_iff₀' (gains c hT).1).mp hs)

def recovers (r : Rig) (f : Profile) (c : Arc) (T ε : ℝ) (k : Axis)
    (estimate : Bands → ℝ) (R : ℝ) := ∀ v u, close c ε u (stream r f c v T) →
      |estimate u - v k| ≤ R

theorem vertical_minimax (c : Arc) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (hε : 0 ≤ ε) :
    let R := ε / (2*mainGain c T)
    recovers r f c T ε 1 (wholeVertical c T) R ∧
      ∀ estimate δ, recovers r f c T ε 1 estimate δ → R ≤ δ := by
  intro R
  refine ⟨fun _ _ h => (band_bound f hT ht h).2,fun e δ h => ?_⟩
  have hp := (gains c hT).1.trans (gains c hT).2
  have hr : 0 ≤ R := div_nonneg hε (by positivity)
  have h₁ : |e 0 - R| ≤ δ :=
    h _ _ (unseen_vertical f c hT ht (s := R) (abs_of_nonneg hr).le)
  have h₂ : |e 0 - -R| ≤ δ :=
    h _ _ (unseen_vertical f c hT ht (s := -R) (by rw [abs_neg,abs_of_nonneg hr]))
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

theorem lateral_minimax (c : Arc) (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k)
    (hε : 0 ≤ ε) :
    let R := ε / sideGain c T
    recovers r f c T ε 2 (halfLateral c T) R ∧
      ∀ estimate δ, recovers r f c T ε 2 estimate δ → R ≤ δ := by
  intro R
  refine ⟨fun u w hw => (le_add_of_nonneg_left (abs_nonneg _)).trans
    (band_bound f hT ht hw).1,fun e δ h => ?_⟩
  have hr : 0 ≤ R := div_nonneg hε (gains c hT).1.le
  have h₁ : |e 0 - R| ≤ δ :=
    h _ _ (unseen_lateral f c hT ht (s := R) (abs_of_nonneg hr).le)
  have h₂ : |e 0 - -R| ≤ δ :=
    h _ _ (unseen_lateral f c hT ht (s := -R) (by rw [abs_neg,abs_of_nonneg hr]))
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.signal
#print axioms Kasumi.Impact.Atlas.Cylinder.band_gains
#print axioms Kasumi.Impact.Atlas.Cylinder.unseen_vertical
#print axioms Kasumi.Impact.Atlas.Cylinder.unseen_lateral
#print axioms Kasumi.Impact.Atlas.Cylinder.vertical_minimax
#print axioms Kasumi.Impact.Atlas.Cylinder.lateral_minimax
