import medium_ann_heatrecord_bands

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Material Set Driven

/-! Exact dyadic encodings of the five point estimates in annulus.json,
per radian and unit axial length at time five quarters. -/
def savedFive : Fin 5 → ℝ := ![78125/262144,3320859907384825/576460752303423488,
  7862511541648345/576460752303423488,4626288397713935/576460752303423488,3/16]

def savedLimit : Fin 5 → ℝ := ![0,25/10^13,13/10^13,18/10^13,0]

theorem heat_reading {b : ℝ} (hb : b ∈ Icc (230179767857777/10^15) (230179767889777/10^15))
    (i : Fin 5) :
    |savedFive i - irreversible 2 b (5/4) (1/8) (1/4) (1/4) (1/32) (1/16) (3/4) (1/2) i|
      ≤ savedLimit i := by
  have hp : 0 < b := by linarith [hb.1]
  have hq := face_pos hp (by norm_num : (0:ℝ) < 5/4)
  have hl := radius_pos hp (by norm_num : (0:ℝ) < 5/4) (by norm_num : (0:ℝ) ≤ 1/8)
  let q := face b (5/4)
  have hw : InnerBand (q^2) := by
    have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 230179767857777/10^15) hb.1 2
    have hd := pow_le_pow_left₀ hp.le hb.2 2
    unfold q face
    constructor <;> linarith
  have hr : rate b (5/4) = 8/5*q^2 := by unfold rate q face; ring
  have hs : (radius b (5/4) (1/8))^2 = q^2+1/4 := by
    rw [radius_sq _ _ (by norm_num)]
    norm_num [q]
  have ho : (radius b (5/4) (1/8+1/4))^2 = q^2+3/4 := by
    rw [radius_sq _ _ (by norm_num)]
    norm_num [q]
  fin_cases i
  · have hM := prescribed (M := 2) (by norm_num)
    change |78125/262144 - front 2*(5/4)^7*Reaction.heat (incident 2)| ≤ 0
    simp only [Reaction.heat,Reaction.push,max_eq_left hM.1.le,hM.2.1]
    norm_num [incident,front,slip,ratio]
  · change |3320859907384825/576460752303423488 -
      1/4*(rate b (5/4))^2*(Real.log (radius b (5/4) (1/8))-Real.log q)| ≤ 25/10^13
    rw [hr]
    exact saved_drag hw (log_ratio_bound hq hl hs hw)
  · change |7862511541648345/576460752303423488 -
      2*(1/32)*(rate b (5/4))^2*(1/q^2-1/(radius b (5/4) (1/8))^2)| ≤ 13/10^13
    rw [hr,hs]
    exact saved_liquid hw
  · change |4626288397713935/576460752303423488 -
      2*(1/16)*(rate b (5/4))^2*
        (1/(radius b (5/4) (1/8))^2-1/(radius b (5/4) (1/8+1/4))^2)| ≤ 18/10^13
    rw [hr,hs,ho]
    exact saved_solid hw
  · change |(3/16 : ℝ) - 3/4*(1/2)^2| ≤ 0
    norm_num

theorem heat_deviation {b : ℝ} (hb : b ∈ Icc (230179767857777/10^15) (230179767889777/10^15)) :
    (∑ i, |savedFive i -
      irreversible 2 b (5/4) (1/8) (1/4) (1/4) (1/32) (1/16) (3/4) (1/2) i|) ≤ 56/10^13 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => heat_reading hb i)).trans ?_
  rw [Fin.sum_univ_succ,Fin.sum_univ_four]
  change (0:ℝ) + (25/10^13 + 13/10^13 + 18/10^13 + 0) ≤ 56/10^13
  norm_num

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.heat_reading
#print axioms Kasumi.FreeBoundary.Medium.Annulus.heat_deviation
