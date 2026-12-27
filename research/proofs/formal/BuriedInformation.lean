import BuriedEquivalent

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {n : ℕ} {S T : Train a}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (t : ℝ)

variable (hm : Matches n S T) (hn : 1 ≤ n)
include hm hn

theorem marginal (F : ℝ → ℝ) :
    read D b y α S t (fun q => F ((q i).v 0)*(q i).ρ) =
    read D b y α T t (fun q => F ((q i).v 0)*(q i).ρ) := by
  let Z : ℝ → ℝ := fun _ => 0
  let B := base D b y α i Z F Z a t
  let u := 2*lag a t*j i*curvature F D
  refine match_affine hm hn _ (-u) (B+u) ?_
  intro p h
  have hs : reads (fun q => F ((q i).v 0)*(q i).ρ) i Z F Z := by
    intro Q _
    simp [sensor,Z]
  rw [convert_cell h D b y α i Z F Z t _ hs,observe h D b y α i Z F Z continuous_const]
  unfold B u Z
  ring

theorem same_information :
    history D b y α L hL S n = history D b y α L hL T n := by
  have hh := match_length hm
  unfold history
  congr 1
  · funext t i
    exact same_cells D b y α _ t hh _ fun u v => mass_equal u D b y α i v t
  · funext t i z
    exact same_cells D b y α _ t hh _ fun u v => momentum_equal u D b y α i v t z
  · funext t i
    exact same_cells D b y α _ t hh _ fun u v => energy_equal u D b y α L hL i v t
  · funext t i
    apply match_affine hm hn _ (2*j i*lag a t) (4*(j i+L i)+6*j i*lag a t)
    intro p h
    rw [stored]
    ring
  · funext t i m
    rw [scaling,scaling,match_scan D b y α t hm m (Nat.le_of_lt_succ m.isLt)]
  · funext t i F
    exact marginal D b y α i t hm hn F.val
  funext t i F
  exact same_cells D b y α _ t hh _ fun u v => transverse_statistics u D b y α i F.val
    F.property v t

omit hm
theorem observation_iff :
    history D b y α L hL S n = history D b y α L hL T n ↔ Matches n S T := by
  refine ⟨fun h m hm => ?_,fun hh => same_information D b y α L hL hh hn⟩
  rw [←decoded D b y α S 0 m le_rfl,←decoded D b y α T 0 m le_rfl]
  apply decode_depends
  intro k hk
  exact congrArg (fun H => H.powers 0 0 ⟨k,Nat.lt_succ_of_le (hk.trans hm)⟩) h

end Kasumi.Buried
#print axioms Kasumi.Buried.marginal
#print axioms Kasumi.Buried.same_information
#print axioms Kasumi.Buried.observation_iff
