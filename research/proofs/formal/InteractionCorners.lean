import InteractionLipschitz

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
variable {j u w : Bool}

def activeWindow (N k m : ℕ) (c : Channels) (e : ℝ) (j : Bool) :=
  N=k+m+1 ∧ 0 ≤ disc (spreadScale s) N (contrast c+e) ∧
    fromD s N k m c e j ≤ toD s N k m c e j

def endChoice (N k m : ℕ) (c : Channels) (e : ℝ) (j u : Bool) :=
  if u then toD s N k m c e j else fromD s N k m c e j

def pointChoice (N k m : ℕ) (c : Channels) (e : ℝ) (j u w : Bool) :=
  let d := endChoice s N k m c e j u
  rowPair s d (if w then axisHigh s k m c e d else axisLow s N c e d)

def corners (N : ℕ) (c : Channels) (e : ℝ) : Set Channels :=
  {v | ∃ k m : ℕ, ∃ j u w : Bool, activeWindow s N k m c e j ∧
    pointChoice s N k m c e j u w = v}

theorem end_branch (h : activeWindow s N k m c e j) (u : Bool) :
    branchOK s N k m c e (endChoice s N k m c e j u) := by
  rw [branch_windows]
  refine ⟨h.1,h.2.1,j,?_⟩
  cases u
  · exact left_mem_Icc.mpr h.2.2
  exact right_mem_Icc.mpr h.2.2

theorem window_point (h : activeWindow s N k m c e j) (u w : Bool) :
    pointChoice s N k m c e j u w ∈ corners s N c e :=
  ⟨k,m,j,u,w,h,rfl⟩

theorem valid_corners (N : ℕ) (c : Channels) (e : ℝ) :
    corners s N c e ⊆ supported s N c e := by
  rintro _ ⟨k,m,j,u,w,h,rfl⟩
  have hn : 0 < N := by rw [h.1];omega
  have hb := end_branch s h u
  have hi := branch_interval s hb
  unfold pointChoice
  apply (row_supported s hn).mpr
  refine ⟨k,m,hb,?_⟩
  cases w
  · exact left_mem_Icc.mpr hi
  exact right_mem_Icc.mpr hi

abbrev CornerIndex (N : ℕ) := Fin N × Bool × Bool × Bool

def trialCorner (N : ℕ) (c : Channels) (e : ℝ) (i : CornerIndex N) :=
  pointChoice s N i.1 (N-i.1-1) c e i.2.1 i.2.2.1 i.2.2.2

theorem candidates_cover (N : ℕ) (c : Channels) (e : ℝ) :
    corners s N c e ⊆ Set.range (trialCorner s N c e) := by
  rintro _ ⟨k,m,j,u,w,h,rfl⟩
  have hn := h.1
  refine ⟨(⟨k,by omega⟩,j,u,w),?_⟩
  simp only [trialCorner,show N-k-1=m by omega]

theorem corners_finite (N : ℕ) (c : Channels) (e : ℝ) : (corners s N c e).Finite :=
  (Set.finite_range _).subset (candidates_cover s N c e)

theorem candidate_count (N : ℕ) : Fintype.card (CornerIndex N) = 8*N := by
  simp only [CornerIndex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.end_branch
#print axioms Kasumi.Interaction.window_point
#print axioms Kasumi.Interaction.valid_corners
#print axioms Kasumi.Interaction.candidates_cover
#print axioms Kasumi.Interaction.corners_finite
#print axioms Kasumi.Interaction.candidate_count
