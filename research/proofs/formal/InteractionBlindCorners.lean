import InteractionBlindWindows
import InteractionBlindLipschitz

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
variable {j : Fin 3}
def activeBlind (N k m : ℕ) (j : Fin 3) :=
  N=k+m+1 ∧ 0 ≤ disc (spreadScale s) N (-cutBase G (lastCut G)) ∧
    startBlind G s N k m j ≤ endBlind G s N k m j

def blindEnd (N k m : ℕ) (j : Fin 3) (u : Bool) :=
  if u then endBlind G s N k m j else startBlind G s N k m j

def blindPoint (N k m : ℕ) (j : Fin 3) (u w : Bool) :=
  let d := blindEnd G s N k m j u
  rowPair s d (if w then measuredHigh G s k m d else measuredLow G s N d)

def blindCorners (N : ℕ) : Set Channels :=
  {v | ∃ k m : ℕ, ∃ j : Fin 3, ∃ u w : Bool, activeBlind G s N k m j ∧
    blindPoint G s N k m j u w = v}

include hc in
theorem blind_end (h : activeBlind G s N k m j) (u : Bool) :
    blindBranch G s N k m (blindEnd G s N k m j u) := by
  rw [blind_windows_iff G s hc]
  refine ⟨h.1,h.2.1,j,?_⟩
  cases u
  · exact left_mem_Icc.mpr h.2.2
  exact right_mem_Icc.mpr h.2.2

theorem blind_point (h : activeBlind G s N k m j) (u w : Bool) :
    blindPoint G s N k m j u w ∈ blindCorners G s N :=
  ⟨k,m,j,u,w,h,rfl⟩

include hc in
theorem valid_blindCorners (N : ℕ) :
    blindCorners G s N ⊆ blindSet G s N := by
  rintro _ ⟨k,m,j,u,w,h,rfl⟩
  have hn : 0 < N := by rw [h.1];omega
  have hb := blind_end G s hc h u
  have hi := blind_interval G s hb
  unfold blindPoint
  apply (blind_row G s hn).mpr
  refine ⟨k,m,hb,?_⟩
  cases w
  · exact left_mem_Icc.mpr hi
  exact right_mem_Icc.mpr hi

abbrev BlindIndex (N : ℕ) := Fin N × Fin 3 × Bool × Bool

def blindTrial (N : ℕ) (i : BlindIndex N) :=
  blindPoint G s N i.1 (N-i.1-1) i.2.1 i.2.2.1 i.2.2.2

theorem blind_cover (N : ℕ) :
    blindCorners G s N ⊆ Set.range (blindTrial G s N) := by
  rintro _ ⟨k,m,j,u,w,h,rfl⟩
  have hn := h.1
  refine ⟨(⟨k,by omega⟩,j,u,w),?_⟩
  simp only [blindTrial,show N-k-1=m by omega]

theorem blindCorners_finite (N : ℕ) : (blindCorners G s N).Finite :=
  (Set.finite_range _).subset (blind_cover G s N)

theorem blind_count (N : ℕ) : Fintype.card (BlindIndex N) = 12*N := by
  simp only [BlindIndex,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.blind_end
#print axioms Kasumi.Interaction.blind_point
#print axioms Kasumi.Interaction.valid_blindCorners
#print axioms Kasumi.Interaction.blind_cover
#print axioms Kasumi.Interaction.blindCorners_finite
#print axioms Kasumi.Interaction.blind_count
