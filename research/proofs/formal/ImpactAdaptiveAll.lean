import ImpactAdaptivePrice

/-! Even a decoder given the entire infinite table of possible mesh outputs has the same minimum worst absolute error. The requested target mesh may be supplied after data acquisition. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
open Atlas.Realization (Admissible Tail)
open Design (Grid)
local notation "Channel" => Design.Channel
variable {T p a B t s : ℝ} {x v : Heat} {d : Grid} {n : ℕ} {R : EightVector}
variable {e y : Channel → ℝ} {tree : Survey Channel n}

open Coupled Atlas
open Crossing (Profile)
open Rail (Rig)
open Hull (Setting Trial)
open Realization (anchor Calibration visible all_integrals)
variable {S : Setting} {g : Profile} {r : Rig} {hp : 0 < p}


def Omniscient (S : Setting) (T : ℝ) (hp : 0 < p) (e : Channel → ℝ)
    (F : (Channel → ℝ) → Grid → EightVector) (B : ℝ) :=
  ∀ x r g, Trial S T x r g → ∀ y : Channel → ℝ,
    (∀ i, |y i-sensors hp S T r g i| ≤ e i) →
    ∀ d j, |F y d j - truth S T r g d j| ≤ B

def decoder (T p : ℝ) (y : Channel → ℝ) :=
  Design.result T p (y ∘ Design.plan T)

theorem five_values (S : Setting) (hT : 0 < T) (hp : 0 < p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (he : e ≤ Design.charge t s) :
    Omniscient S T hp e (decoder T p) (Design.ceiling p t s) := by
  intro x r g hr y hy d j
  rw [hardware hp T S x r g hr] at hy
  rw [truth_eq hr]
  exact Design.any_grid hT hp ht hs (fun i => (hy _).trans (he (Design.plan T i))) d j

variable {F : (Channel → ℝ) → Grid → EightVector}

theorem table_trade (h : Omniscient S T hp e F B) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (he : Design.refined t s ≤ e) (d : Grid)
    (hu : x + Design.extreme p t s ∈ realizable S T)
    (hl : x - Design.extreme p t s ∈ realizable S T) (i : Fin 5) :
    |Design.extreme p t s i| +
      |F (Design.response T p x) d (i.castLE (by decide)) - x i| ≤ B := by
  let y := Design.response T p x
  let v := Design.extreme p t s
  have hh (w : Heat) (hw : w ∈ realizable S T) (hy : ∀ k, |y k-Design.scalar T p k w| ≤ e k) :
      |F y d (i.castLE (by decide))-w i| ≤ B := by
    obtain ⟨r,g,hr⟩ := hw
    rw [←initial T d w i,←truth_eq hr]
    exact h _ _ _ hr y (by rw [hardware hp T S w r g hr]; exact hy) d _
  have hs' (k) : |Design.scalar T p k v| ≤ e k :=
    (Design.saturation hp T ht hs k).le.trans (he k)
  have hz (k) : y k = Design.scalar T p k x := rfl
  have h₁ := hh (x+v) hu (fun k => by
    rw [hz k,map_add,←sub_sub,sub_self,zero_sub,abs_neg]
    exact hs' k)
  have h₂ := hh (x-v) hl (fun k => by
    rw [hz k,map_sub,sub_sub_cancel]
    exact hs' k)
  rw [Pi.add_apply,←sub_sub,abs_sub_comm] at h₁
  rw [Pi.sub_apply,sub_eq_add_neg (x i),←sub_sub,abs_sub_comm] at h₂
  exact balance h₁ h₂

theorem full_price (hc : Configured S) (hT : 0 < T) (hp : 0 < p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hl : Design.refined t s ≤ e)
    (hu : e ≤ Design.charge t s) :
    IsLeast {B | ∃ F, Omniscient S T hp e F B} (Design.ceiling p t s) := by
  refine ⟨⟨_,five_values S hT hp ht hs hu⟩,?_⟩
  rintro B ⟨F,h⟩
  let a := |Design.ceiling p t s|+|floorHeat S T|+1
  have ha : 0 < a := by unfold a; positivity
  have hf : floorHeat S T < a := by
    unfold a
    linarith only [le_abs_self (floorHeat S T),abs_nonneg (Design.ceiling p t s)]
  have hb : Design.ceiling p t s ≤ a := by
    unfold a
    linarith only [le_abs_self (Design.ceiling p t s),abs_nonneg (floorHeat S T)]
  have hv (i) := (Design.size hp ht hs i).trans hb
  have h₁ := in_lab hc hT ha hf hv
  have h₂ : core a - Design.extreme p t s ∈ realizable S T := by
    rw [sub_eq_add_neg]
    exact in_lab hc hT ha hf fun i => by simpa using hv i
  have hq (i) : |Design.extreme p t s i| ≤ B :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      (table_trade h ht hs hl Design.firstGrid h₁ h₂ i)
  apply max_le
  · exact (le_abs_self _).trans (hq 0)
  have hr : |-(2*t/p+16*s)| ≤ B := hq 4
  rw [abs_neg] at hr
  exact (le_abs_self _).trans hr

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.five_values
#print axioms Kasumi.Impact.Port.Adaptive.table_trade
#print axioms Kasumi.Impact.Port.Adaptive.full_price
