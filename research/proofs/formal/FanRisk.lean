import FanThreshold
import BuriedRisk

/-! Exact worst-case risks for a passive history and for a history extended by a single bounded-error measurement of the next pressure power. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
open Buried (Matches)
variable {a : Range} {t : ℝ} {S T : Train a} {n N : ℕ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open Buried (worstRadius effective centerVal)
variable (t : ℝ) (ha : a.lo < a.hi) (hn : 2 ≤ N) (ht : t ∈ Icc (0:ℝ) (window a))
variable {u ε : ℝ} (hu : 0 ≤ u) (he : 0 ≤ ε)

def shockCenter (N : ℕ) (H : History a (N-1)) :=
  centerVal {x | ∃ V : Train a, V.points.length=N ∧
    history D B α V (N-1)=H ∧ x=readShock D B z α L hL V t}

def noisyCenter (u ε : ℝ) (N : ℕ) (H : History a (N-1)) (y : ℝ) :=
  centerVal {x | ∃ V : Train a, V.points.length=N ∧
    history D B α V (N-1)=H ∧ |scan D B z α V u N-y| ≤ ε ∧ x=readShock D B z α L hL V t}

def guarantee (a : Range) (u ε : ℝ) (N : ℕ) (K : ℝ) (E : History a (N-1) → ℝ → ℝ) :=
  ∀ S : Train a, S.points.length=N → ∀ y : ℝ, |scan D B z α S u N-y| ≤ ε →
    |readShock D B z α L hL S t-E (history D B α S (N-1)) y| ≤ K

include hn ht ha
theorem optimal (hS : S.points.length=N) :
    |readShock D B z α L hL S t - shockCenter D B z α L hL t N (history D B α S (N-1))| ≤
      worstRadius a N t := by
  unfold shockCenter
  refine Buried.center_inside ⟨S,hS,rfl,rfl⟩ ?_
  rintro _ ⟨V,hV,hv,rfl⟩
  have hm := (observation_iff D B α (by omega)).mp hv
  rw [shock_link _ _ _ _ _ _ _ _ ht,shock_link _ _ _ _ _ _ _ _ ht,worstRadius]
  have hg := Buried.diameter D (fun _ => z) 0 α L hL t ha hn ht hV hS
    (Buried.same_information _ _ _ _ _ _ hm (by omega))
  linarith only [hg]

theorem minimax (K : ℝ) :
    (∃ E : History a (N-1) → ℝ, ∀ T : Train a, T.points.length=N →
     |readShock D B z α L hL T t - E (history D B α T (N-1))| ≤ K) ↔
       worstRadius a N t ≤ K := by
  refine ⟨?_,fun h => ⟨shockCenter D B z α L hL t N,fun _ hv =>
    (optimal D B z α L hL t ha hn ht hv).trans h⟩⟩
  rintro ⟨E,h⟩
  have h₁ := h _ (Buried.ring_count a N 0)
  have h₂ := h _ (Buried.ring_count a N π)
  obtain ⟨hh,_,_,hg,_⟩ := tradeoff (a:=a) D B z α L hL t ht
    (by omega : 1 ≤ N-1) (by omega : N-1 < N)
  rw [hh] at h₁
  unfold worstRadius
  linarith only [hg,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

include he hu
theorem band_upper :
    guarantee D B z α L hL t a u ε N (worstRadius (effective a u N ε hu he) N t)
      (noisyCenter D B z α L hL t u ε N) := by
  intro S hS y hy
  unfold noisyCenter
  refine Buried.center_inside ⟨S,hS,rfl,hy,rfl⟩ ?_
  rintro _ ⟨V,hV,hv,hx,rfl⟩
  have hm := (observation_iff D B α (by omega)).mp hv
  rw [shock_link _ _ _ _ _ _ _ _ ht,shock_link _ _ _ _ _ _ _ _ ht]
  rw [scan_same _ _ _ _ _ _ hu] at hx hy
  exact Buried.noisy_diameter D (fun _ => z) 0 α L hL t hn ht hu
    (Buried.resolves a hu he (by omega)) hV hS
    (Buried.same_information _ _ _ _ _ _ hm (by omega)) y hx hy ha

theorem minimax_noise (K : ℝ) :
    (∃ E, guarantee D B z α L hL t a u ε N K E) ↔
      worstRadius (effective a u N ε hu he) N t ≤ K := by
  refine ⟨?_,fun h => ⟨_,fun _ hs y hy =>
    (band_upper D B z α L hL t ha hn ht hu he _ hs y hy).trans h⟩⟩
  rintro ⟨E,h⟩
  obtain ⟨U,V,y,hU,hV,hW,hx,hy,hG⟩ := Buried.noisy_pair D (fun _ => z) 0 α L hL t hn ht hu
    (Buried.resolves a hu he (by omega))
  rw [←scan_same D B z α U N hu] at hx
  rw [←scan_same D B z α V N hu] at hy
  have h₁ := h _ hU y hx
  have h₂ := h _ hV y hy
  have hm := (Buried.observation_iff _ _ _ _ _ _ (by omega)).mp hW
  rw [equal_history D B α hm (by omega),shock_link _ _ _ _ _ _ _ _ ht] at h₁
  rw [shock_link _ _ _ _ _ _ _ _ ht] at h₂
  linarith only [hG,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

end Kasumi.Fan
#print axioms Kasumi.Fan.optimal
#print axioms Kasumi.Fan.minimax
#print axioms Kasumi.Fan.band_upper
#print axioms Kasumi.Fan.minimax_noise
