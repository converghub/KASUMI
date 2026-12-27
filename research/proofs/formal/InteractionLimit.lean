import InteractionApproach
import InteractionGauges
import BuriedWeakCurl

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

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def currents (i : I) (m : Kind) (n : Axis V) (e : Event) :=
  stream n (g P.L P.hL i) (eventState P T ξ e i) m

structure LimitOn (σ : ℝ) (q : I → State V) : Prop where
  nonempty : (approach (geometry P) (site ξ k.val) r d t u σ).NeBot
  primitive : ∀ i, Tendsto (fun e => components (eventState P T ξ e) i)
    (approach (geometry P) (site ξ k.val) r d t u σ) (𝓝 (components q i))
  currents : ∀ n i m, Tendsto (Kasumi.Interaction.currents P T ξ i m n)
    (approach (geometry P) (site ξ k.val) r d t u σ)
    (𝓝 (stream n (g P.L P.hL i) (q i) m))

  drag : Tendsto (fun e => frictionGauge (eventState P T ξ e))
    (approach (geometry P) (site ξ k.val) r d t u σ)
    (𝓝 (frictionGauge q))

theorem on_sheet_field :
    lifted P c w (onSheet (geometry P) c r d t u) = value P.D P.B u.2 w t (r*d.pos t) := by
  rw [lifted,offset_sheet]
  rfl

theorem state_limit (hr : r^2=1) {σ : ℝ} (hσ : σ^2=1)
    (hw : ContinuousLayer w) (h : Presents P T ξ k r d t u σ w) :
    LimitOn P T ξ k r d t u σ (value P.D P.B u.2 w t (r*d.pos t)) := by
  let e₀ := onSheet (geometry P) (site ξ k.val) r d t u
  have hvar (i : I) : Varies (fun e => lifted P (site ξ k.val) w e i) :=
    gas_cont P hw continuous_fst.fst (offset_cont (geometry P) _) continuous_snd.snd i
  have prop (G : (I → State V) → ℝ × ℝ × (V → ℝ))
      (hG : Continuous fun e => G (lifted P (site ξ k.val) w e)) :
      Tendsto (fun e => G (eventState P T ξ e)) (approach (geometry P) (site ξ k.val) r d t u σ)
        (𝓝 (G (value P.D P.B u.2 w t (r*d.pos t)))) := by
    rw [←on_sheet_field P (site ξ k.val) r d t u]
    exact ((hG.tendsto e₀).mono_left nhdsWithin_le_nhds).congr'
      (h.mono fun _ he => congrArg G he.symm)
  refine ⟨genuine_side (geometry P) _ _ _ _ _ hr σ hσ,?_,?_,?_⟩
  · intro i
    exact prop (fun q => components q i)
      ((hvar i).rho.prodMk ((hvar i).pressure.prodMk (continuous_pi (hvar i).velocity)))
  · intro n i m
    rw [←on_sheet_field P (site ξ k.val) r d t u]
    have hflux := stream_cont (hvar i) n (g P.L P.hL i) m
    exact ((hflux.tendsto e₀).mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ he =>
      congrArg (fun q => stream n (g P.L P.hL i) (q i) m) he.symm)
  rw [←on_sheet_field P (site ξ k.val) r d t u]
  have hd : Continuous fun e => frictionGauge (lifted P (site ξ k.val) w e) :=
    continuous_finset_sum Finset.univ fun i _ => heat_cont hvar i
  exact ((hd.tendsto e₀).mono_left nhdsWithin_le_nhds).congr'
    (h.mono fun _ he => congrArg frictionGauge he.symm)

end Kasumi.Interaction
#print axioms Kasumi.Interaction.on_sheet_field
#print axioms Kasumi.Interaction.state_limit
