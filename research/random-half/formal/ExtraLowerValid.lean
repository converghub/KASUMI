import ExtraLowerBands

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
open Cert
namespace Ledger
variable (E : Ledger)



structure Checked : Prop where
  S : 0 < E.A.S
  D : 0 < E.A.D
  Y : 0 < E.A.E
  z : 0 < E.A.z
  rim : E.design.L.Y = Rim.Y
  eta : E.design.L.η = 7/8
  X0 : ∀ j, E.A.X j 0 = 0
  X8 : ∀ j, E.A.X j 8 = 0
  F0 : E.F 0 = 0
  last : E.A.discrepancy 128 1024 = 0
  scanY : every (E.A.testY 128) 1025 = true
  scanX : every E.check 513 = true

theorem valid (h : E.Checked) : E.design.Valid := by
  have hp := h.S
  have hz := h.z
  refine ⟨?_,h.rim,h.eta,?_,?_,?_,?_,?_,?_,?_,?_,
    fun x hx => E.clear hp h.D x (test h.scanX x (by omega))⟩
  · simp only [design,Atlas.layout]
    positivity
  · simp [design,Atlas.layout,interp,h.X0]
  · simp [design,Atlas.layout,interp,h.X8]
  · intro j i
    simp only [design,Atlas.layout,interp]
    positivity
  · intro j
    simp only [design]
    positivity
  · simp [design,h.F0]
  · intro x
    simp only [design]
    positivity
  · rw [← abs_eq_zero,design,E.A.dev_eq hp h.Y,h.last,Nat.cast_zero,zero_div]
  intro y hy
  have t := E.A.vertical (m:=512) (w:=64) hp h.Y y (test h.scanY y (by omega))
  exact ⟨t.1,t.2.2⟩

end Ledger

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Ledger.valid
