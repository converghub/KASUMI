import medium_acc_system
import medium_acc_cover

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-! Binary64 entries interpreted as their exact dyadic values. The five
energies are increments on the wet interval [1/2,1], per unit area. -/
def measuredB : ℝ := 6675175009635209/18014398509481984
def measuredP : ℝ := 2851250421501179/1125899906842624
def measuredHeat : Fin 5 → ℝ := ![21/256,8874778839732467/576460752303423488,
  8874778839732467/288230376151711744,6656084129799351/144115188075855872,
  8874778839732467/144115188075855872]

def radiusHeat : Fin 5 → ℝ := ![0,44/10^12,88/10^12,132/10^12,176/10^12]

structure Reading (b p : ℝ) : Prop where
  position : |measuredB - b| ≤ 81/10^11
  pressure : |measuredP - p| ≤ 162/10^11
  positionRange : b ∈ Icc (37054664865/10^11) (37054665026/10^11)
  pressureRange : p ∈ Icc (253241909192/10^11) (253241909515/10^11)

variable {b c p : ℝ} {R V X Q U : ℝ → ℝ}

set_option maxHeartbeats 1400000 in
theorem read_two (h : Resolved 2 b R V) (hc : Chart 2 b R V X) :
    Reading b (wallP 2 b R) := by
  obtain ⟨hx,hx',hs,hs'⟩ := box_two h hc 1 (by constructor <;> norm_num)
  have h1 := hc.finish
  norm_num [slip,ratio] at h1
  rw [h1] at hx hx' hs hs'
  norm_num [xl,xu,sl,su,tailK,ratio,tailP] at hx hx' hs hs'
  have hr := (h.eqs _ (right_mem_Icc.mpr h.width.le)).1
  have hp : wallP 2 b R = (5/4)*(R b)^2/2 := by norm_num [wallP,tailK,ratio,tailP]
  have hlo : 2516157334075/10^12 < 5/4*R b := by linarith
  have lo := pow_le_pow_left₀ (by norm_num) hlo.le 2
  have hi := pow_le_pow_left₀ (by positivity) hs'.le 2
  constructor
  · rw [abs_le,measuredB]; constructor <;> linarith
  · rw [abs_le,measuredP]; constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith

theorem record_window (h : Reading b p) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    Wet b p (1/8) 1 t := by
  obtain ⟨hl,hu⟩ := h.positionRange
  have hh := h.pressureRange.1
  have h0 : 0 < t := by linarith [ht.1]
  have hb : 0 < b := by linarith
  have hp : 0 < p := by linarith
  refine ⟨h0,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht.1 4) hp.le]
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le ht.2 2) hb.le]

theorem entry_exact (b p : ℝ) :
    (∫ u in (1/2:ℝ)..1, fiveHeat 2 b (loss b p) u 0) = 21/256 := by
  have hr := prescribed (M := 2) (by norm_num)
  rw [heat_window]
  simp only [heatFactor,Fin.cons_zero,Reaction.heat,Reaction.push,max_eq_left hr.1.le,hr.2.1]
  norm_num [incident]

theorem loss_exact (hb : 0 < b) (p : ℝ) (i : Fin 4) :
    (∫ u in (1/2:ℝ)..1, fiveHeat 2 b (loss b p) u i.succ) =
      21*b*p*(i.val+1:ℝ)/1280 := by
  rw [heat_window]
  simp only [heatFactor,Fin.cons_succ,loss]
  field_simp
  ring

theorem heat_record (h : Reading b p) (i : Fin 5) :
    |measuredHeat i - (∫ u in (1/2:ℝ)..1, fiveHeat 2 b (loss b p) u i)| ≤ radiusHeat i := by
  obtain ⟨bl,bu⟩ := h.positionRange
  obtain ⟨pl,pu⟩ := h.pressureRange
  have hb : 0 < b := by linarith
  have lo := mul_le_mul bl pl (by norm_num) hb.le
  have hi := mul_le_mul bu pu (by linarith) (by norm_num)
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [entry_exact]
    norm_num [measuredHeat,radiusHeat]
  · rw [loss_exact hb,abs_le]
    fin_cases j
    · change -(44/10^12) ≤ (8874778839732467/576460752303423488) - 21*b*p*(↑(0:ℕ)+1)/1280 ∧
        (8874778839732467/576460752303423488) - 21*b*p*(↑(0:ℕ)+1)/1280 ≤ 44/10^12
      norm_num
      constructor <;> linarith only [lo,hi]
    · change -(88/10^12) ≤ (8874778839732467/288230376151711744) - 21*b*p*(↑(1:ℕ)+1)/1280 ∧
        (8874778839732467/288230376151711744) - 21*b*p*(↑(1:ℕ)+1)/1280 ≤ 88/10^12
      norm_num
      constructor <;> linarith only [lo,hi]
    · change -(132/10^12) ≤ (6656084129799351/144115188075855872) - 21*b*p*(↑(2:ℕ)+1)/1280 ∧
        (6656084129799351/144115188075855872) - 21*b*p*(↑(2:ℕ)+1)/1280 ≤ 132/10^12
      norm_num
      constructor <;> linarith only [lo,hi]
    · change -(176/10^12) ≤ (8874778839732467/144115188075855872) - 21*b*p*(↑(3:ℕ)+1)/1280 ∧
        (8874778839732467/144115188075855872) - 21*b*p*(↑(3:ℕ)+1)/1280 ≤ 176/10^12
      norm_num
      constructor <;> linarith only [lo,hi]

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.read_two
#print axioms Kasumi.FreeBoundary.Medium.Driven.record_window
#print axioms Kasumi.FreeBoundary.Medium.Driven.entry_exact
#print axioms Kasumi.FreeBoundary.Medium.Driven.loss_exact
#print axioms Kasumi.FreeBoundary.Medium.Driven.heat_record
