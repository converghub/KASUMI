import PacketInput

/-! The scalar certificate characterizes both the existence and the impossibility of a six-term error contract before the observations are made. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

open Kasumi.PressureScan Kasumi.BuriedFV
variable {m : ℕ} (I : Input m) (hi : I.ok=true)

theorem accepts {r z : ℚ} {o : Ordering} (h : audit I r z=some o) :
    o=heatOrder (I.n+1) I.B I.D I.time r I.prob := by
  rw [audit] at h
  split at h
  · rename_i ht
    obtain ⟨hb,hd,hv,hw⟩ := data I ht
    have hs : 0≤I.time := by exact_mod_cast hw.1
    exact Ray.unique (sound (by omega) hb hd hv hs h) (exact (by omega) hb hd hv hs r)
  contradiction

variable (D₀ : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {H : List ℝ} {τ : Fin m → ℝ}

theorem guarantee (hτ : ∀ i, 0≤τ i) (hs : Schedule (domain I hi) H)
    (ht : (I.time:ℝ)=H.sum) (r : ℚ) :
    (∃ z o, audit I r z=some o ∧ o≠.gt) ↔
      ∃ Z, uniform D₀ g y₀ α L hL (domain I hi) (I.n+2)
        (hear (domain I hi) (I.n+2) (liftAll I.prob)) τ
        (box (errors (liftAll I.prob))) H r Z := by
  obtain ⟨hb,hd,hv,_⟩ := data I hi
  rw [←permit D₀ g y₀ α L hL (open_domain I hi) (by omega) hb hd hv hτ hs ht]
  obtain ⟨p,_,hp⟩ := emits I hi r
  exact ⟨fun ⟨_,_,he,ho⟩ => (accepts I he) ▸ ho,fun ho => ⟨_,_,hp,ho⟩⟩

theorem impossible (hτ : ∀ i, 0≤τ i) (hs : Schedule (domain I hi) H)
    (ht : (I.time:ℝ)=H.sum) (r : ℚ) :
    (∃ z, audit I r z=some .gt) ↔
      ∀ Z, ¬uniform D₀ g y₀ α L hL (domain I hi) (I.n+2)
        (hear (domain I hi) (I.n+2) (liftAll I.prob)) τ
        (box (errors (liftAll I.prob))) H r Z := by
  obtain ⟨hb,hd,hv,_⟩ := data I hi
  rw [←reject D₀ g y₀ α L hL (open_domain I hi) (by omega) hb hd hv hτ hs ht]
  obtain ⟨p,_,hp⟩ := emits I hi r
  exact ⟨fun ⟨_,he⟩ => (accepts I he).symm,fun ho => ⟨_,hp.trans (congrArg some ho)⟩⟩

end Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.accepts
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.guarantee
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.Packet.impossible
