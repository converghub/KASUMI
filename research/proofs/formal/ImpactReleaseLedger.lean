import ImpactReleaseHeats
import ImpactReleaseTotals
import ImpactReleaseStorage

/-! All five entries are positive even if both reflections expand. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) {S : Stack} (w : Window S)

theorem totals_pos (hn : Expanding S) :
    0 < dragTotal d w ∧ 0 < liquidTotal d w ∧ 0 < solidTotal d w ∧ 0 < slipTotal d w := by
  have hh := mul_pos (by norm_num : (0:ℝ)<4) (exposure_pos w hn)
  obtain ⟨ha,_,hc,_⟩ := Film.totals_pos d w
  exact ⟨ha,mul_pos hh (fluid_pos d),hc,mul_pos hh (joint_pos d)⟩

def ledger : Balance.Ledger where
  first := sectionAt d .caloric ones (waiting w) w.start
  last := terminal d w .caloric ones w.finish
  exterior := boundary d w .caloric ones
  work := reversibleWork d w ones
  front := throughout w (fun a e => shock d a e ones)
  drag := throughout w (fun a e => dragLoss d a e ones) + middleDrag d w ones
  fluid := throughout w (fun a e => liquidLoss d a e ones)
  solid := throughout w (fun a e => solidLoss d a e ones)
  slip := throughout w (fun a e => slipLoss d a e ones)

theorem entries (h : S.Oriented) (hn : Expanding S) :
    Balance.heats (ledger d w) =
      ![4*w.events,dragTotal d w,liquidTotal d w,solidTotal d w,slipTotal d w] := by
  rw [Balance.heats]
  simp only [ledger,shock_total d w hn,drag_total d w h hn,liquid_total d w h hn,
    solid_total d w h hn,slip_total d w hn]

theorem strictly_positive (h : S.Oriented) (hn : Expanding S) :
    ∀ i, 0 < Balance.heats (ledger d w) i := by
  rw [entries d w h hn]
  obtain ⟨a,b,c,s⟩ := totals_pos d w hn
  intro i
  fin_cases i
  · exact mul_pos (by norm_num : (0:ℝ)<4) w.events_positive
  · exact a
  · exact b
  · exact c
  exact s

theorem conservation (h : S.Oriented) (hn : Expanding S) :
    let m := ledger d w
    m.last - m.first + m.exterior - m.work = m.front + m.drag + m.fluid + m.solid + m.slip := by
  simp only [ledger,budget d w h hn]
  unfold releases generated throughout early
  ring

theorem five (h : S.Oriented) (hn : Expanding S) : Balance.Closed (ledger d w) := by
  have p := strictly_positive d w h hn
  exact ⟨conservation d w h hn,(p 0).le,(p 1).le,(p 2).le,(p 3).le,(p 4).le⟩

theorem storage_change (h : S.Oriented) (hn : Expanding S) :
    (ledger d w).last - (ledger d w).first = storage d w := storage_identity d w h hn

theorem partition_ratio (hn : Expanding S) : slipTotal d w / liquidTotal d w = d.V / d.α := by
  have m := exposure_pos w hn
  have v := d.viscosity
  have s := d.shear
  rw [slipTotal,liquidTotal,jointRate,fluidRate]
  field_simp
  ring

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.totals_pos
#print axioms Kasumi.Impact.Film.Release.entries
#print axioms Kasumi.Impact.Film.Release.strictly_positive
#print axioms Kasumi.Impact.Film.Release.conservation
#print axioms Kasumi.Impact.Film.Release.five
#print axioms Kasumi.Impact.Film.Release.storage_change
#print axioms Kasumi.Impact.Film.Release.partition_ratio
