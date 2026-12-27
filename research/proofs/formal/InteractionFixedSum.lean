import InteractionGridImage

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

variable {N : ℕ} {v w u : Channels} (s : Instant a)
variable {f g : Fin N → ℝ}

def segmentAt (f g : Fin N → ℝ) (d : ℝ) (k : Fin N) :=
  interpolated (g k) d (f k)

theorem grid_sum (f : Fin N → ℝ) :
    together (gridPair a s f) = 4*lag a s * ((∑ k, f k) - N) := by
  simp only [together,gridPair,partner,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

theorem segment_sum (d : ℝ) (f g : Fin N → ℝ) :
    together (gridPair a s (segmentAt f g d)) =
      (1-d)*together (gridPair a s f) + d*together (gridPair a s g) := by
  simp only [grid_sum,segmentAt,interpolated,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem vertical_fill (hv : v ∈ imagePairs s N) (hw : w ∈ imagePairs s N)
    (h₁ : together v = together u) (h₂ : together w = together u) (h : u.1 ∈ Icc v.1 w.1) :
    u ∈ imagePairs s N := by
  obtain ⟨f,hf,rfl⟩ := hv
  obtain ⟨g,hg,rfl⟩ := hw
  have hm : MapsTo (segmentAt f g) (Icc 0 1) (cartesian a N) :=
    fun _ hd k => interp_admits hd (hf k) (hg k)
  have hc : Continuous (segmentAt f g) := by unfold segmentAt interpolated;fun_prop
  have ht : ContinuousOn (fun d => (gridPair a s (segmentAt f g d)).1) (Icc 0 1) :=
    ((continuous_grid s N).comp hc.continuousOn hm).fst
  have hzero : segmentAt f g 0 = f := by ext; simp [segmentAt,interpolated]
  have hone : segmentAt f g 1 = g := by ext; simp [segmentAt,interpolated]
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc zero_le_one ht
    (show u.1 ∈ Icc (gridPair a s (segmentAt f g 0)).1 (gridPair a s (segmentAt f g 1)).1
     by rwa [hzero,hone])
  have hu := segment_sum s d f g
  rw [h₁,h₂] at hu
  refine ⟨segmentAt f g d,hm hd,Prod.ext he ?_⟩
  dsimp only at he
  unfold together at hu
  linarith only [hu,he]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.grid_sum
#print axioms Kasumi.Interaction.segment_sum
#print axioms Kasumi.Interaction.vertical_fill
