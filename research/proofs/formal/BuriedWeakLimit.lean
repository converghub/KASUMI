import BuriedWeakApproachSides

/-! Primitive variables and every oblique Euler or thermodynamic current have actual one-sided limits in the moving geometry. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

def components (q : I → State V) (i : I) := ((q i).ρ,(q i).p,(q i).v)

structure LimitOn (σ : ℝ) (q : I → State V) : Prop where
  nonempty : (approach P (site ξ k.val) r d t u σ).NeBot
  primitive : ∀ i, Tendsto (fun e => components (eventState P T ξ e) i)
    (approach P (site ξ k.val) r d t u σ) (𝓝 (components q i))
  currents : ∀ n i m, Tendsto (Kasumi.BuriedWeak.currents P T ξ i m n)
    (approach P (site ξ k.val) r d t u σ)
    (𝓝 (stream n (g P.L P.hL i) (q i) m))

theorem on_sheet_field :
    lifted P c w (onSheet P c r d t u) = value P.D P.b u.2 w t (r*d.pos t) := by
  rw [lifted,offset_sheet]
  rfl

theorem state_limit (hc : Continuous P.b) (hr : r^2=1) {σ : ℝ} (hσ : σ^2=1)
    (hw : Global w) (h : Presents P T ξ k r d t u σ w) :
    LimitOn P T ξ k r d t u σ (value P.D P.b u.2 w t (r*d.pos t)) := by
  let e₀ := onSheet P (site ξ k.val) r d t u
  have hvar (i : I) : Varies (fun e => lifted P (site ξ k.val) w e i) :=
    varies hc hw continuous_fst.fst (offset_cont P _) continuous_snd.snd i
  have prop (G : (I → State V) → ℝ × ℝ × (V → ℝ))
      (hG : Continuous fun e => G (lifted P (site ξ k.val) w e)) :
      Tendsto (fun e => G (eventState P T ξ e)) (approach P (site ξ k.val) r d t u σ)
        (𝓝 (G (value P.D P.b u.2 w t (r*d.pos t)))) := by
    rw [←on_sheet_field P (site ξ k.val) r d t u]
    exact ((hG.tendsto e₀).mono_left nhdsWithin_le_nhds).congr'
      (h.mono fun _ he => congrArg G he.symm)
  refine ⟨genuine_side P _ _ _ _ _ hr σ hσ,?_,?_⟩
  · intro i
    exact prop (fun q => components q i)
      ((hvar i).rho.prodMk ((hvar i).pressure.prodMk (continuous_pi (hvar i).velocity)))
  intro n i m
  rw [←on_sheet_field P (site ξ k.val) r d t u]
  have hflux := stream_cont (hvar i) n (g P.L P.hL i) m
  exact ((hflux.tendsto e₀).mono_left nhdsWithin_le_nhds).congr' (h.mono fun _ he =>
    congrArg (fun q => stream n (g P.L P.hL i) (q i) m) he.symm)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.on_sheet_field
#print axioms Kasumi.BuriedWeak.state_limit
