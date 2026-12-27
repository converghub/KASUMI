import InteractionFiniteHull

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

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {q r : ℝ} {k m N : ℕ}
variable (s : Instant a) {v : Channels} {d : ℝ}
variable {c : Channels} {e z : ℝ}

open scoped Classical
def activeIndex (N : ℕ) (c : Channels) (e : ℝ) (i : CornerIndex N) :=
  activeWindow s N i.1 (N-i.1-1) c e i.2.1

def cornerScan (N : ℕ) (c : Channels) (e : ℝ) : Finset Channels :=
  (Finset.univ.filter (activeIndex s N c e)).image (trialCorner s N c e)

theorem scan_iff :
    v ∈ cornerScan s N c e ↔ v ∈ corners s N c e := by
  rw [cornerScan,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact window_point s (Finset.mem_filter.mp hi).2 _ _
  rintro ⟨k,m,j,u,w,h,rfl⟩
  have hn := h.1
  refine ⟨(⟨k,by omega⟩,j,u,w),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simpa only [activeIndex,show N-k-1=m by omega] using h
  simp only [trialCorner,show N-k-1=m by omega]

theorem scan_set (N : ℕ) (c : Channels) (e : ℝ) :
    (cornerScan s N c e : Set Channels)=corners s N c e := by
  ext v; exact scan_iff s

theorem scan_bound (N : ℕ) (c : Channels) (e : ℝ) :
    (cornerScan s N c e).card ≤ 8*N := by
  apply Finset.card_image_le.trans
  rw [←candidate_count N,←Finset.card_univ]
  exact Finset.card_filter_le ..

theorem scan_support (hn : 0 < N) :
    (cornerScan s N c e).Nonempty ↔ (supported s N c e).Nonempty := by
  rw [corners_decide s hn,←scan_set]
  rfl

end Kasumi.Interaction
#print axioms Kasumi.Interaction.scan_iff
#print axioms Kasumi.Interaction.scan_set
#print axioms Kasumi.Interaction.scan_bound
#print axioms Kasumi.Interaction.scan_support
