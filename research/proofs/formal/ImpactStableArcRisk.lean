import ImpactStableArcBook

/-! The exact joint risk of the pressure and five heat channels plus a signed three-error enclosure. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Stability
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope

open PhaseAffine
open Crossing (Profile)
open Curved (shock)
variable {r : Rig} {hp : 0 < (r.material true).p}
variable (v : Reconstruction (r.material true) hp r.o.rise)
variable (f : Profile)

variable {φ : Scalar}

variable (c : Rim.Arc)
open Control

open Film
variable {a b : ℝ} {ws : List Wall} {R S : ℝ}

theorem flat_sample (h : Rim.Sample r c ws a b) : Sample r ws a b :=
  ⟨h.time,h.compact,h.inside.trans inter_subset_left,h.crosses⟩

theorem arc_contrast (h : Rim.Sample r c ws a b) (u : ℝ) (w : Fin 5 → ℝ) (q : ℝ) :
    observe u w (arcBook r f c ws a b q) - observe u w (book r f ws a b q) =
    observe u w (Rim.ledger r f c ws a b) - observe u w (Rail.ledger r f ws a b) := by
  rw [arc_shift f c h,shift f (flat_sample c h),observe_swap,observe_swap]
  ring

theorem arc_risk (h : Rim.Sample r c ws a b) (u : ℝ) (w : Fin 5 → ℝ)
    (D α β γ estimate radius : ℝ) (hr : 0 ≤ R) (hs : 0 ≤ S) :
    (∀ l : Models r, ∀ x y z, CoupledErrors D R S x y z →
      |observe u w (arcBook r f c ws a b (heat l)) + α*x + β*y + γ*z - estimate| ≤ radius) ↔
    |observe u w (arcBook r f c ws a b (cap r/2)) + α*D - estimate| +
      price u w (width r (Control.unit (slab a b ws))) R S α β γ ≤ radius := by
  let d := observe u w (Rim.ledger r f c ws a b) - observe u w (Rail.ledger r f ws a b)
  have e (q : ℝ) : observe u w (arcBook r f c ws a b q) =
      observe u w (book r f ws a b q) + d :=
    eq_add_of_sub_eq' (arc_contrast f c h u w q)
  have hx (p x y z : ℝ) : p+d+α*x+β*y+γ*z-estimate =
      p+α*x+β*y+γ*z-(estimate-d) := by ring
  have hy (p : ℝ) : p+d+α*D-estimate = p+α*D-(estimate-d) := by ring
  simp only [e,hx,hy,risk f (flat_sample c h) u w D α β γ (estimate-d) radius hr hs]

theorem exact_when (h : Rim.Sample r c ws a b) (u : ℝ) (w : Fin 5 → ℝ)
    (D α β γ : ℝ) (hr : 0 < R) (hs : 0 < S) :
    (∃ y, ∀ l : Models r, ∀ x t z, CoupledErrors D R S x t z →
      observe u w (arcBook r f c ws a b (heat l)) + α*x + β*t + γ*z = y) ↔
      w 0 = u ∧ α = β ∧ β = γ := by
  have hn (x : ℝ) : 0 ≤ |x| := abs_nonneg _
  have hw : 0 < width r (Control.unit (slab a b ws))/2 := half_pos (wide (Rim.sees h))
  let y := observe u w (arcBook r f c ws a b (cap r/2)) + α*D
  constructor
  · rintro ⟨t,ht⟩
    have H := (arc_risk f c h u w D α β γ t 0 hr.le hs.le).mp
      (fun l x v z he => by rw [ht l x v z he,sub_self,abs_zero])
    have H' : price u w (width r (Control.unit (slab a b ws))) R S α β γ ≤ 0 :=
      le_trans (le_add_of_nonneg_left (hn _)) H
    have hl := mul_nonneg (hn (w 0-u)) hw.le
    have hm := mul_nonneg (hn (α-β)) hr.le
    have hj := mul_nonneg (hn (β-γ)) hs.le
    rw [price,Film.margin] at H'
    have hL := hl.antisymm (by linarith only [H',hm,hj])
    have hM := hm.antisymm (by linarith only [H',hl,hj])
    have hJ := hj.antisymm (by linarith only [H',hl,hm])
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hL.symm).resolve_right hw.ne')),
      sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hM.symm).resolve_right hr.ne')),
      sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hJ.symm).resolve_right hs.ne'))⟩
  rintro ⟨hw',h1,h2⟩
  refine ⟨y,fun l x t z he => sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
  apply (arc_risk f c h u w D α β γ y 0 hr.le hs.le).mpr _ l x t z he
  simp [price,Film.margin,y,hw',h1,h2]

end Kasumi.Impact.Atlas.Rail.Stability
#print axioms Kasumi.Impact.Atlas.Rail.Stability.flat_sample
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_contrast
#print axioms Kasumi.Impact.Atlas.Rail.Stability.arc_risk
#print axioms Kasumi.Impact.Atlas.Rail.Stability.exact_when
