import FanGridWitness
import FanLevelEstimate

/-! Sharp conditional uncertainty given a feasible finite vector of normalized velocity readings. The dominant component is the signed spatial discrepancy. -/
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

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

variable {η y : ℝ} (he : 0 ≤ η)

open BuriedFV (Components Within closeSum)
variable {N : ℕ} (T : Train a) (Y : ℕ → ℝ)
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (σ : Policy)
variable {u : ℝ} {H : List ℝ} (hs : Schedule a 0 H)

def justified (a : Range) (H : List ℝ) (N : ℕ) (η K : ℝ) (Y : ℕ → ℝ) (E : Components) :=
  ∀ T : Train a, T.points.length=N → levelsFit a T η Y →
    Within K (actual D B z α L hL T σ H) E

variable (hy : readingsOK a N η Y) {K : ℝ}

include he hs hy
theorem conditioned_lower {E : Components} (hE : justified D B z α L hL σ a H N η K Y E) :
    radiusU a N H.sum η Y ≤ K := by
  obtain ⟨S,hs₀,hs₁,hs₂⟩ := realize_levels Y (N:=N) (fun k => lowU a η (Y k))
    (fun k => sufficientU (hy k) (left_mem_Icc.mpr (interval_order he a _)))
  obtain ⟨T,ht₀,ht₁,ht₂⟩ := realize_levels Y (N:=N) (fun k => highU a η (Y k))
    (fun k => sufficientU (hy k) (right_mem_Icc.mpr (interval_order he a _)))
  have h₁ := (abs_le.mp (hE S hs₀ hs₁).space).2
  have h₂ := (abs_le.mp (hE T ht₀ ht₁).space).1
  simp only [actual,spatial_error D B z α L hL _ (end_time hs).1,scaled,
    hs₀,ht₀,hs₂,ht₂] at h₁ h₂
  simp only [radiusU,localWidth,Finset.sum_sub_distrib]
  linarith only [h₁,h₂]

omit hy in
theorem conditioned_upper (N : ℕ) (hu : 0 ≤ u) :
    justified D B z α L hL σ a H N η (radiusU a N H.sum η Y) Y
      (levelEstimate a α L σ H N u η Y) := by
  intro T h hT
  subst N
  exact levels_bound he T Y D B z α L hL σ hs hu hT

theorem posterior_sharp (K : ℝ) :
    (∃ E, justified D B z α L hL σ a H N η K Y E) ↔ radiusU a N H.sum η Y ≤ K := by
  exact ⟨fun ⟨_,hv⟩ => conditioned_lower he Y D B z α L hL σ hs hy hv,
    fun hk => ⟨_,fun T h hT => looser
      (conditioned_upper he Y D B z α L hL σ hs N le_rfl T h hT) hk⟩⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.conditioned_lower
#print axioms Kasumi.Fan.conditioned_upper
#print axioms Kasumi.Fan.posterior_sharp
