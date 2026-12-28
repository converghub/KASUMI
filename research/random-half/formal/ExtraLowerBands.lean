import ExtraLowerLedger

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
open Cert
namespace Ledger
variable (E : Ledger)
variable (hs : 0 < E.A.S) (hd : 0 < E.A.D)
include hs hd


theorem drift_eq (x : ℕ) : E.design.F x = (E.drift x:ℝ)/E.Z := by
  simp only [design,drift,Z,Nat.cast_mul]
  field_simp
  ring

theorem wall_eq (x : ℕ) (hz : 2*E.drift x ≤ E.A.z*E.A.B 64 x) :
    E.design.wall x = 7*(E.ridge x:ℝ)/(2*E.Z) := by
  rw [Design.wall,E.drift_eq hs hd,design,Atlas.B_eq,ridge,Nat.cast_sub hz]
  simp only [Atlas.layout,Z,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem span_eq (x : ℕ) : |E.design.weight x| = (E.span x:ℝ)/E.Z := by
  rw [Design.weight,E.drift_eq hs hd,E.drift_eq hs hd,design,Atlas.M_eq,span,delta_cast]
  rw [← Nat.abs_cast E.Z,← abs_div]
  congr 1
  simp only [Nat.abs_cast]
  simp only [Atlas.layout,Z,Nat.cast_mul,Nat.cast_add]
  field_simp
  ring

theorem clear (x : ℕ) (hc : E.check x = true) : E.design.Clear x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hz⟩,hi⟩,hj⟩,hk⟩ := hc
  have hp : (0:ℝ) < E.Z := Nat.cast_pos.mpr (Nat.mul_pos hd hs)
  have h1 := (Nat.cast_le (α:=ℝ)).mpr hb
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hi
  have h3 := (Nat.cast_le (α:=ℝ)).mpr hj
  have h4 := (Nat.cast_le (α:=ℝ)).mpr hk
  push_cast at h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [design,Atlas.M_eq]
    exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr ha)
  · rw [E.drift_eq hs hd,H_eq,← add_div,div_le_one hp]
    exact h1
  · rw [E.wall_eq hs hd x hz]
    positivity
  · rw [E.wall_eq hs hd x hz,U_eq]
    rw [show _+_=(224*(E.ridge x:ℝ)+E.U x)/(64*E.Z) by ring, div_le_one (by positivity)]
    exact h2
  · rw [E.wall_eq hs hd x hz,E.drift_eq hs hd,H_eq,U_eq]
    rw [show _+_=(112*(E.ridge x:ℝ)+32*(E.drift x+E.H x:ℝ)+E.U x)/(32*E.Z) by ring,
      div_le_iff₀ (by positivity)]
    linarith only [h3]
  rw [E.span_eq hs hd,V_eq,show E.design.L.G = (E.A.g:ℝ)/E.A.S from rfl]
  rw [show _+_=(8*(E.span x:ℝ)*E.A.g+E.V x*E.A.S:ℝ)/(E.Z*E.A.S) by field_simp; ring,
    div_le_one (by positivity)]
  exact h4

end Ledger

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Ledger.clear
