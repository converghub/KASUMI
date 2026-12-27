import CubicWindowJoint

/-! For positive rational pressure budgets, both the exact feasibility verdict and the rational physical target use the original normalization. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Transfer.Compact.Packet Kasumi.BuriedFV
variable {a : Range} {J : List ℝ} {mode : Bool} {δ ξ : ℚ}

theorem scalar_target (x : ℝ) : target x=allowance 3 3 x := by
  rw [target, Lobe.first_budget (by decide : 0<3)]
  ring

theorem fraction_exact (mode : Bool) (hm : 0<m) (hd : 0<δ) (ξ : ℚ) :
    accepts mode δ (target ξ)=true ↔
      (if mode then CanRespond 2 m (ξ:ℝ) δ else CanRead 2 m (ξ:ℝ) δ) := by
  rw [exact_solver hm hd,target_cast,scalar_target]
  cases mode <;> rfl

theorem chosen (mode : Bool) (ε : ℚ) (he : 0<ε) :
    accepts mode (quantum (exponent mode ε he)) ε=true :=
  (exponent_exact mode he _).mpr le_rfl

theorem from_packet (I : Input 0) (hi : I.ok=true) (hn : I.n=1)
    (hx : 0<ξ) (hy : ξ<1) (hs : Schedule (domain I hi) J)
    (ht : (I.time:ℝ)=J.sum) (hp : 0<J.sum) (hc : accepts mode δ (target ξ)=true)
    (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i) :
    Lobe.solves D₀ g₀ y₀ α L hL (domain I hi) 2 J δ (need I ξ) := by
  obtain ⟨hd,ha⟩ := (accepts_exact ..).mp hc
  obtain ⟨_,hh,_⟩ := of_decide_eq_true hi
  have hw : (domain I hi).lo<(domain I hi).hi := Rat.cast_lt.mpr hh
  have hy' : (ξ:ℝ)<1 := by exact_mod_cast hy
  obtain ⟨hv,hu,he⟩ := cubic_fraction hw (Rat.cast_pos.mpr hx) hy'
  rw [target_cast] at ha
  rw [at_fraction I hi hx.le hy.le,ht,hn]
  refine six D₀ g₀ y₀ α L hL hs hp hv hu hd (mode:=mode) ?_
  rwa [he]

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.scalar_target
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.fraction_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.chosen
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.from_packet
