import ImpactBoundaryFamily

/-! Sharp distinction between an exterior observation and a one-sided
seam trace. Even complete normal flux data on the two outer faces,
every periodic exterior test, reversible time moments, both total
endpoint energies and the measured total leave an open interval of
admissible liquid viscous heats when the material rates are unknown. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

variable (d : Setup) {S : Stack} (w : Window S) (e : Setup)

def WallAgreement :=
  ∀ b i z, z ∈ w.box → normalFlux e w b i 1 z = normalFlux d w b i 1 z

theorem site_mem {t : ℝ} (ht : t ∈ Icc w.start 0) : site S t ∈ w.box := by
  have hl := half_pos S.deep
  have hr := half_lt_self S.deep
  rw [Window.box_eq]
  constructor <;> intro k <;> fin_cases k
  · exact ht.1
  · exact (w.left_neg.trans hl).le
  · exact le_rfl
  · exact show (0:ℝ) ≤ 1/2 by norm_num
  · exact ht.2.trans (S.time_pos.trans w.late).le
  · exact (hr.trans w.right_gt).le
  · exact zero_le_one
  exact show (1:ℝ)/2 ≤ 1 by norm_num

theorem wall_iff :
    WallAgreement d w e ↔
      drift e w.start ^ 2 = drift d w.start ^ 2 ∧
      fluidRate e + jointRate e = fluidRate d + jointRate d := by
  constructor
  · intro he
    have hf : (samples e w true true).first = (samples d w true true).first := by
      change normalFlux e w true true 1 (site S w.start) / _ =
        normalFlux d w true true 1 (site S w.start) / _
      rw [he _ _ _ (site_mem w ⟨le_rfl,w.early.le⟩)]
    have hs : (samples e w true true).second = (samples d w true true).second := by
      change normalFlux e w true true 1 (site S 0) / _ = normalFlux d w true true 1 (site S 0) / _
      rw [he _ _ _ (site_mem w ⟨w.early.le,le_rfl⟩)]
    have hu : drift e w.start ^ 2 = drift d w.start ^ 2 := by
      rw [←infer_square e w true true,←infer_square d w true true,inferredSquare,inferredSquare,
        hf,hs]
    rw [samples_eq,samples_eq,hu] at hf
    dsimp only at hf
    exact ⟨hu,by linarith only [hf]⟩
  rintro ⟨hu,hr⟩ b i z hz
  obtain ⟨hm,ha⟩ := same_mass d w e b i z hz
  have ht : drift e (z 0)^2 = drift d (z 0)^2 := by
    rw [←Relax.restart e w.start,←Relax.restart d w.start,Relax.decay,Relax.decay,
      mul_pow,mul_pow,hu]
  rw [normal_law _ _ _ _ _ _ hz,normal_law _ _ _ _ _ _ hz,hm,ha,ht]
  linear_combination Solution.shearingMass d w b i z * hr

theorem wall_sum (h : S.Oriented) (hw : WallAgreement d w e) :
    Solution.heating e w ones 2 + Solution.heating e w ones 4 =
      Solution.heating d w ones 2 + Solution.heating d w ones 4 := by
  have he := ((wall_iff d w e).mp hw).2
  simp only [Solution.totals _ _ h,Solution.entries _ _ h]
  change Solution.liquidTotal e w + Solution.slipTotal e w =
    Solution.liquidTotal d w + Solution.slipTotal d w
  simp only [Solution.liquidTotal,Solution.slipTotal,←mul_add,he]

def Observed (A B f g : ℝ) (N : ℕ) : Prop :=
  WallAgreement d w e ∧
  (∀ φ, (∀ b, Continuous (φ b)) → (∀ b, Solution.EndPeriodic (φ b)) →
    fluxTotal e w φ = fluxTotal d w φ) ∧
  (∀ F, Continuous F → actualWork e w (Solution.timeTest F) = actualWork d w (Solution.timeTest F)) ∧
  (Solution.ledger e w).first = (Solution.ledger d w).first ∧
  (Solution.ledger e w).last = (Solution.ledger d w).last ∧
  Hybrid.reading e w A B f g N = Hybrid.reading d w A B f g N

variable {A B f g : ℝ} {N : ℕ} (h : S.Oriented) (hn : 0 < N)
  (ha : A ∈ Icc 0 (Hybrid.initialSpace w)) (hb : B ∈ Icc 0 (Hybrid.finalSpace w))
  (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1)
include h hn ha hb hf hg

theorem resplit_observed {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Observed d w (resplit d p hp) A B f g N :=
  ⟨exterior_same d w hp,fun _ => exterior_tests d w hp h,fun _ => same_work _ w d h,
    (same_budget d w hp h).1,(same_budget d w hp h).2.1,same_reading d w hp h hn ha hb hf hg⟩

theorem viscous_range :
    {v | ∃ e, Observed d w e A B f g N ∧ Solution.heating e w ones 2 = v} =
      Ioo 0 (Solution.heating d w ones 2 + Solution.heating d w ones 4) := by
  have hp (a : Setup) (j : Fin 5) : 0 < Solution.heating a w ones j := by
    rw [Solution.totals a w h]
    exact Solution.strictly_positive a w h j
  ext v
  constructor
  · rintro ⟨a,ho,rfl⟩
    rw [←wall_sum d w a h ho.1]
    exact ⟨hp _ _,lt_add_of_pos_right _ (hp a 4)⟩
  rintro ⟨hl,hr⟩
  let T := Solution.heating d w ones 2 + Solution.heating d w ones 4
  have ht : 0 < T := add_pos (hp d 2) (hp d 4)
  have hu : v / T ∈ Ioo (0:ℝ) 1 := ⟨div_pos hl ht,(div_lt_one ht).mpr hr⟩
  exact ⟨_,resplit_observed d w h hn ha hb hf hg hu,
    (resplit_heating d w hu h).1.trans (div_mul_cancel₀ _ ht.ne')⟩

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.site_mem
#print axioms Kasumi.Impact.Boundary.wall_iff
#print axioms Kasumi.Impact.Boundary.wall_sum
#print axioms Kasumi.Impact.Boundary.resplit_observed
#print axioms Kasumi.Impact.Boundary.viscous_range
