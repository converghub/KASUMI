import ImpactHeats
import ImpactShockSum
import CoupledBalance

/-! One ledger for the same mechanically coupled encounter. Every entry
is an integral of a separately specified source or a physical flux. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S)

def ledger : Balance.Ledger where
  first := sectionAt d .caloric ones (waiting w) w.start
  last := sectionAt d .caloric ones (coupled w) w.finish
  exterior := boundary d w .caloric ones
  work := reversibleWork d w ones
  front := timeline w (fun a e => shock d a e ones)
  drag := timeline w (fun a e => dragLoss d a e ones)
  fluid := timeline w (fun a e => liquidLoss d a e ones)
  solid := timeline w (fun a e => solidLoss d a e ones)
  slip := timeline w (fun a e => slipLoss d a e ones)

theorem entries (h : S.Oriented) (hn : Nonexpanding S) :
    Balance.heats (ledger d w) =
      ![4*w.events,dragTotal d w,liquidTotal d w,solidTotal d w,slipTotal d w] := by
  rw [Balance.heats]
  simp only [ledger,shock_total d w hn,drag_total d w h hn,liquid_total d w h hn,
    solid_total d w h hn,slip_total d w hn]

theorem strictly_positive (h : S.Oriented) (hn : Nonexpanding S) :
    ∀ i, 0 < Balance.heats (ledger d w) i := by
  rw [entries d w h hn]
  obtain ⟨a,b,c,s⟩ := totals_pos d w
  intro i
  fin_cases i
  · exact mul_pos (by norm_num : (0:ℝ)<4) w.events_positive
  · exact a
  · exact b
  · exact c
  exact s

theorem conservation (h : S.Oriented) (hn : Nonexpanding S) :
    let m := ledger d w
    m.last - m.first + m.exterior - m.work = m.front + m.drag + m.fluid + m.solid + m.slip := by
  simp only [ledger,budget d w h hn]
  unfold releases generated timeline
  ring

theorem five (h : S.Oriented) (hn : Nonexpanding S) : Balance.Closed (ledger d w) := by
  have p := strictly_positive d w h hn
  exact ⟨conservation d w h hn,(p 0).le,(p 1).le,(p 2).le,(p 3).le,(p 4).le⟩

theorem formula (h : S.Oriented) (hn : Nonexpanding S) :
    let m := ledger d w
    m.last - m.first + m.exterior - m.work =
      4 * (w.events + waterMass S *
        ((drift d w.start ^ 2 - drift d w.finish ^ 2)/2 +
          elapsed w * (fluidRate d + jointRate d)) + steelMass w * elapsed w * solidRate d) := by
  intro m
  have k := (Balance.heat_sum (five d w h hn)).1
  rw [entries d w h hn,Fin.sum_univ_five] at k
  change _ = m.last - m.first + m.exterior - m.work at k
  rw [←k]
  change 4*w.events + dragTotal d w + liquidTotal d w + solidTotal d w + slipTotal d w = _
  unfold dragTotal liquidTotal solidTotal slipTotal
  ring

theorem power_share (h : S.Oriented) (hn : Nonexpanding S) :
    (ledger d w).slip / (ledger d w).fluid = d.V / d.α := by
  simp only [ledger,slip_total d w hn,liquid_total d w h hn,partition_ratio]

theorem recover_rate (h : S.Oriented) (hn : Nonexpanding S) :
    (ledger d w).solid / (4 * steelMass w * elapsed w) = solidRate d ∧
    (ledger d w).fluid / (4 * waterMass S * elapsed w) = fluidRate d ∧
    (ledger d w).slip / (4 * waterMass S * elapsed w) = jointRate d := by
  have hs := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (steel_mass_pos w)) (elapsed_pos w)
  have hf := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (water_mass_pos S)) (elapsed_pos w)
  simp only [ledger,solid_total d w h hn,liquid_total d w h hn,slip_total d w hn,
    solidTotal,liquidTotal,slipTotal,mul_div_cancel_left₀ _ hs.ne',mul_div_cancel_left₀ _ hf.ne',
    and_self]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.entries
#print axioms Kasumi.Impact.Film.strictly_positive
#print axioms Kasumi.Impact.Film.conservation
#print axioms Kasumi.Impact.Film.five
#print axioms Kasumi.Impact.Film.formula
#print axioms Kasumi.Impact.Film.power_share
#print axioms Kasumi.Impact.Film.recover_rate
