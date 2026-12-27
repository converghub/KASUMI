import InteractionBlindBrackets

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
variable (hc : 0 < G.c.2+G.e)

open scoped Classical
def blindIndex (N : ℕ) (i : BlindIndex N) :=
  activeBlind G s N i.1 (N-i.1-1) i.2.1

def blindScan (N : ℕ) : Finset Channels :=
  (Finset.univ.filter (blindIndex G s N)).image (blindTrial G s N)

theorem blind_scan_iff :
    v ∈ blindScan G s N ↔ v ∈ blindCorners G s N := by
  rw [blindScan,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact blind_point G s (Finset.mem_filter.mp hi).2 _ _
  rintro ⟨k,m,j,u,w,h,rfl⟩
  have hn := h.1
  refine ⟨(⟨k,by omega⟩,j,u,w),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simpa only [blindIndex,show N-k-1=m by omega] using h
  simp only [blindTrial,show N-k-1=m by omega]

theorem blind_scan_set (N : ℕ) :
    (blindScan G s N : Set Channels)=blindCorners G s N := by
  ext v; exact blind_scan_iff G s

theorem blind_scan_bound (N : ℕ) :
    (blindScan G s N).card ≤ 12*N := by
  apply Finset.card_image_le.trans
  rw [←blind_count N,←Finset.card_univ]
  exact Finset.card_filter_le ..

include hc in
theorem blind_scan_support (hn : 0 < N) :
    (blindScan G s N).Nonempty ↔ (blindSet G s N).Nonempty := by
  rw [blindCorners_decide G s hc hn,←blind_scan_set]
  rfl


theorem blind_live (hn : 0 < N) (h : (blindSet G s N).Nonempty) : 0 < G.c.2+G.e := by
  obtain ⟨w,hw⟩ := h
  have e : partner a.lo = 4*(a.lo-1)/(a.lo+3) := by
    have hp : 0 < a.lo+3 := by linarith only [a.strong]
    unfold partner rate
    field_simp
    ring
  have hp : 0 < (lowPair a N s).2 := by
    simp only [lowPair,homogeneous,e]
    have hl := Buried.lag_pos a s.property.1
    have hq := sub_pos.mpr a.strong
    have hh : 0 < a.lo+3 := by linarith only [a.strong]
    positivity
  exact pos_of_mul_pos_left ((hp.trans_le (image_order s hw.1).1.2).trans_le
    (blind_windows G s hw).2.2) (G.pos.le.trans G.ordered)

def boundedScan (N : ℕ) : Finset Channels :=
  if 0 < G.c.2+G.e then blindScan G s N else ∅

theorem bounded_count (N : ℕ) : (boundedScan G s N).card ≤ 12*N := by
  rw [boundedScan]
  split
  · exact blind_scan_bound G s N
  simp

theorem bounded_nonempty (hn : 0 < N) :
    (boundedScan G s N).Nonempty ↔ (blindSet G s N).Nonempty := by
  rw [boundedScan]
  split_ifs with h₁
  · exact blind_scan_support G s h₁ hn
  exact iff_of_false (by simp) (fun h => h₁ (blind_live G s hn h))

theorem bounded_exact (hn : 0 < N) (h : (blindSet G s N).Nonempty) :
    (boundedScan G s N : Set Channels) = blindCorners G s N := by
  rw [boundedScan,if_pos (blind_live G s hn h),blind_scan_set]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.blind_scan_iff
#print axioms Kasumi.Interaction.blind_scan_set
#print axioms Kasumi.Interaction.blind_scan_bound
#print axioms Kasumi.Interaction.blind_scan_support
#print axioms Kasumi.Interaction.blind_live
#print axioms Kasumi.Interaction.bounded_count
#print axioms Kasumi.Interaction.bounded_nonempty
#print axioms Kasumi.Interaction.bounded_exact
