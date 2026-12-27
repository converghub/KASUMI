import FiniteWidthResponsePrecision

/-! Every positive subwindow of doubled width below one contributes a necessary bound, including widths for which the polynomial construction does not attain it. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {δ : ℚ}

def CanRespond (n m : ℕ) (x d : ℝ) :=
  ∃ p R, Lobe.admissible n p ∧
    Responds n m d (fun _ => 0) p R (m*allowance (n+1) (n+1) x)

theorem can_respond_iff (hm : 0<m) (hd : 0≤d) :
    CanRespond n m x d ↔ Offered n (2*d) (2*allowance (n+1) (n+1) x) := by
  have hf : ∀ p, Lobe.admissible n p →
      ((∃ R, Responds n m d (fun _ => 0) p R (m*allowance (n+1) (n+1) x)) ↔
        Budget p 1 (2*d) (2*allowance (n+1) (n+1) x)) := by
    intro p hp
    simpa [Lobe.surcharge] using equivalent_box (B:=allowance (n+1) (n+1) x)
      hp hm hd (E:=fun _ => 0) (fun _ _ => le_rfl)
  constructor
  · rintro ⟨p,R,hp,hh⟩
    exact ⟨_,hp,(hf p hp).mp ⟨R,hh⟩⟩
  rintro ⟨p,hp,hb⟩
  obtain ⟨R,hu⟩ := (hf p hp).mpr hb
  exact ⟨p,R,hp,hu⟩

theorem subwindow_forces (hn : 1≤n) (hm : 0<m) (h : CanRespond n m x d)
    (hv : 2*v∈Ioo (0:ℝ) 1) (he : v≤d) :
    radius n v≤allowance (n+1) (n+1) x := by
  obtain ⟨p,hp,hb⟩ := (can_respond_iff hm (by linarith only [hv.1,he])).mp h
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr
    (floor_bound hn hv ⟨_,hp,budget_down hb (by linarith only [he])⟩)

theorem centered_pass_iff {hi : I.ok=true} (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)
    (hm : 0<m) :
    centeredPass I R₀ δ=true ↔ admissibleQ (I.n+1) δ=true ∧
      CanRespond (I.n+1) m (percent (domain I hi) v) (δ:ℝ) := by
  rw [centered_pass_exact I R₀ h,centered_test (by omega),radius_exact,Lobe.divider]
  apply and_congr_right
  intro hd
  exact (response_target (by omega) hm hd _).symm

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.can_respond_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.subwindow_forces
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_pass_iff
