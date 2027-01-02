import medium_ann_gas_budget_shear
import medium_ann_material_total
import medium_ann_axial
import medium_ann_inverse

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven Wave

def irreversible (M b t L A α μ η β s : ℝ) : Fin 5 → ℝ :=
  let H := rate b t
  let l := radius b t L
  ![front M*t^7*Reaction.heat (incident M),
    α*H^2*(Real.log l-Real.log (face b t)), 2*μ*H^2*(1/(face b t)^2-1/l^2),
    2*η*H^2*(1/l^2-1/(radius b t (L+A))^2), β*s^2]

def reversibleRate (M b t : ℝ) (R V : ℝ → ℝ) :=
  t^7*((∫ x in (front M)..b, -(tailK M*(R x)^2/2)*(x*deriv V x+V x)) +
    front M * Sweep.reversible (incident M))

def ringMechanical (M b t : ℝ) (R V : ℝ → ℝ) (L A ρl ρs G β s : ℝ) :=
  t^8*(∫ x in (front M)..b, x*(R x*(V x)^2/2)) +
    radialEnergy b t L A ρl ρs G + ρs*A*(axialSpeed t A ρs (β*s))^2/2

def outerPower (b t P L A ρl ρs α μ G η β s : ℝ) :=
  rate b t*solidT b t P L ρl ρs α μ G η (radius b t (L+A)) +
    β*s*(axialSpeed t A ρs (β*s)+s)

def provided (M b t : ℝ) (R : ℝ → ℝ) (L A ρl ρs α μ G η β s : ℝ) :=
  t^7*front M*supply M + outerPower b t (wallP M b R) L A ρl ρs α μ G η β s

def inferred (M b t L A ρl ρs G : ℝ) (p : Taps) :=
  front M*t^7*Reaction.heat (incident M) + recoveredWork (rate b t) (face b t)
    (radius b t L) (radius b t (L+A)) (recoverTaps b t L A ρl ρs G p) + p.force*p.slip

theorem total_five (M b t L A α μ η β s : ℝ) :
    (∑ i, irreversible M b t L A α μ η β s i) =
    front M*t^7*Reaction.heat (incident M) + recoveredWork (rate b t) (face b t)
    (radius b t L) (radius b t (L+A)) ⟨α,μ,η,β⟩ + β*s^2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  simp [irreversible,recoveredWork]
  ring

variable {M b t L A ρl ρs α μ G η β s : ℝ} {R V : ℝ → ℝ}

theorem positive_five (hM : 1 < M) (hb : 0 < b) (ht : 0 < t)
    (hL : 0 < L) (hA : 0 < A) (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hβ : 0 < β) (hs : 0 < s) (i : Fin 5) :
    0 < irreversible M b t L A α μ η β s i := by
  obtain ⟨hH,hq,hm,hl,ho⟩ := ordered_taps hb ht hL hA
  have ha : 0 < front M := div_pos (slip_pos hM) (by norm_num)
  have hj : 0 < Reaction.heat (incident M) := Reaction.heat_strict (prescribed hM).1
  have hq' := hm.trans hl
  have hl' := hq.trans hq'
  have hn := sub_pos.mpr (Real.log_lt_log hq hq')
  have hp := sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hq)
    (pow_lt_pow_left₀ hq' hq.le (by norm_num : (2:ℕ) ≠ 0)))
  have hv := sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hl')
    (pow_lt_pow_left₀ ho hl'.le (by norm_num : (2:ℕ) ≠ 0)))
  fin_cases i
  · exact mul_pos (mul_pos ha (pow_pos ht 7)) hj
  · exact mul_pos (mul_pos hα (pow_pos hH 2)) hn
  · exact mul_pos (mul_pos (mul_pos two_pos hμ) (pow_pos hH 2)) hp
  · exact mul_pos (mul_pos (mul_pos two_pos hη) (pow_pos hH 2)) hv
  · exact mul_pos hβ (pow_pos hs 2)

theorem mechanical_rate (hb : 0 < b) (ht : 0 < t) (hL : 0 < L) (hA : 0 < A)
    (hg : GasBudget M b R V) (ha : AxialLaws b t L A ρs G β s) (ρl α μ η : ℝ) :
    HasDerivAt (fun u => ringMechanical M b u R V L A ρl ρs G β s)
      (provided M b t R L A ρl ρs α μ G η β s - reversibleRate M b t R V -
        ∑ i, irreversible M b t L A α μ η β s i) t := by
  have hr := radial_total_budget hb ht hL hA (wallP M b R) ρl ρs α μ G η
  have hx : HasDerivAt (fun u => ρs*A*(axialSpeed u A ρs (β*s))^2/2)
      (β*s*(axialSpeed t A ρs (β*s)+s)-β*s^2) t := by
    have hh := ((ha.acceleration.pow 2).const_mul (ρs*A)).div_const 2
    exact hh.congr_deriv (hh.deriv.symm.trans (eq_sub_of_add_eq ha.power))
  have hk := ((hasDerivAt_id' t).pow 8).mul_const
    (∫ x in (front M)..b, x*(R x*(V x)^2/2))
  refine ((hk.add hr).add hx).congr_deriv ?_
  rw [total_five]
  simp only [provided,supply,outerPower,wallP,rate,reversibleRate,recoveredWork,
    Nat.cast_ofNat,Nat.reduceSub,mul_one]
  linear_combination t^7*hg.split

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.total_five
#print axioms Kasumi.FreeBoundary.Medium.Annulus.positive_five
#print axioms Kasumi.FreeBoundary.Medium.Annulus.mechanical_rate
