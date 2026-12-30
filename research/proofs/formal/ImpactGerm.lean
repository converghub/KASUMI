import ImpactGermAnalytic
import ImpactGermBounds
import ImpactGermCrystal

/-! Calibrated inverse problem for deformable crystals. For each fixed
compression, a heat value attained by any smooth compatible law at one
event under the energy sample constraints is attained by one smooth
positive-temperature law simultaneously for every axis, boost and event.
All sample germs, both trace germs and the seven-current responses are
then fixed. The strict first-family condition retains its shear threshold. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine Set

theorem measured_tune {K : Set (ℝ × ℝ)} {l r : Body} {x : X} {ν : Vec}
    {D a b q : ℝ} {u : Caloric} (h : SolidFront l r x ν D u a b)
    (hu : Smooth u) (hm : 0 < rate l x ν D) (hq : Measured K l r x ν D u a b q) :
    ∃ v, Tuned u v (volume l x) (volume r x) a b (q / rate l x ν D) ∧ GermsOn K u v := by
  rcases measured_permitted h hu hq with rfl|⟨hs,hv,hp,hg⟩
  · refine ⟨u,⟨⟨id,fun _ _ => id⟩,fun _ => Filter.EventuallyEq.rfl,Filter.EventuallyEq.rfl,
      ?_⟩,fun _ _ => Filter.EventuallyEq.rfl⟩
    rw [heating,if_pos hm.le,mul_div_cancel_left₀ _ hm.ne',sub_sub_cancel]
  have hb := (sub_nonneg.mp (nonneg_of_mul_nonneg_right h.entropy hm)).lt_of_ne hs
  simp only [mixed,required,outletEnergy,if_pos hm.le,h.right.energy,abs_of_pos hm] at hg
  exact gap_tune hu (inv_pos.mpr h.right.density) hv hb (div_pos hp hm) hg

def UniformTrial (K : Set (ℝ × ℝ)) (A : Crystal) (d q : ℝ) :=
  ∃ v, Smooth v ∧ Warm v ∧ GermsOn K (thermalEOS A) v ∧
    ∀ ν, dot ν ν = 1 → ∀ w, CrystalTrial A ν w v d q

variable (A : Crystal) {ν : Vec} {d : ℝ}

theorem reference_heat (ν w : Vec) (d : ℝ) (x : X) :
    heating (crystal A ν w 0) (crystal A ν w d) x ν (speed A ν w d) (thermalEOS A)
      (specificEntropy A 0) (specificEntropy A d) = shockPower A d := by
  have ht (δ : ℝ) : Real.exp (specificEntropy A δ) = temperature A δ :=
    Real.exp_log (temperature_pos A δ)
  simp only [heating,upstream_rate,if_pos (impedance_pos A d).le,volume_crystal,thermalEOS,
    ht,temperature,shockPower]
  ring

theorem uniform_equivalent (hd : 0 < d) (hu : d < 1) (hn : dot ν ν = 1) (w : Vec) (x : X)
    (K : Set (ℝ × ℝ)) (q : ℝ) :
    UniformTrial K A d q ↔
    Measured K (crystal A ν w 0) (crystal A ν w d) x ν (speed A ν w d) (thermalEOS A)
      (specificEntropy A 0) (specificEntropy A d) q := by
  constructor
  · rintro ⟨v,hv,_,hg,ht⟩
    obtain ⟨_,_,_,hf,he,_⟩ := (ht ν hn w).fields x
    exact ⟨v,hv,values_of_germs hg,hf,he⟩
  intro hq
  have hm : 0 < rate (crystal A ν w 0) x ν (speed A ν w d) :=
    by rw [upstream_rate]; exact impedance_pos A d
  obtain ⟨v,hv,hg⟩ := measured_tune (crystal_front A w hn hd hu x) (smooth_thermalEOS A) hm hq
  rw [volume_crystal,volume_crystal,upstream_rate] at hv
  exact ⟨v,hv.smooth (smooth_thermalEOS A),keeps_warm hv.toPreserves (warm_thermalEOS A),
    hg,fun _ hn' w' => crystal_trial A hd hu hn' w' hv⟩

theorem uniform_range (hd : 0 < d) (hu : d < 1) (K : Set (ℝ × ℝ)) (q : ℝ) :
    UniformTrial K A d q ↔ q = shockPower A d ∨ 0 < q ∧
      Gap K (thermalEOS A) (1-d) (specificEntropy A 0)
        (temperature A d + A.p*d - q / impedance A d) := by
  let ν : Vec := ![1,0,0]
  have hn : dot ν ν = 1 := by simp [ν,dot,Fin.sum_univ_three]
  have h := crystal_front A 0 hn hd hu 0
  have hv : (1:ℝ)-0 ≠ 1-d := by linarith only [hd]
  rw [uniform_equivalent A hd hu hn 0 0,samples_iff_germs h (smooth_thermalEOS A),
    calibrated_range h (smooth_thermalEOS A)]
  simp only [Permitted,ne_eq,reference_heat,(crystal_entropy A hd).ne,volume_crystal,hv,mixed,
    required,outletEnergy,upstream_rate,if_pos (impedance_pos A d).le,
    abs_of_pos (impedance_pos A d),not_false_eq_true,true_and]
  rfl

theorem uniform_identifiable (hd : 0 < d) (hu : d < 1) (K : Set (ℝ × ℝ)) :
    (∀ q, UniformTrial K A d q → q = shockPower A d) ↔
      (1-d,specificEntropy A 0) ∈ closure K := by
  let ν : Vec := ![1,0,0]
  have hn : dot ν ν = 1 := by simp [ν,dot,Fin.sum_univ_three]
  have h := crystal_front A 0 hn hd hu 0
  have hv : (1:ℝ)-0 ≠ 1-d := by linarith only [hd]
  simp only [uniform_equivalent A hd hu hn 0 0,samples_iff_germs h (smooth_thermalEOS A),
    ←reference_heat A ν 0 d 0,calibrated_identifiable h (smooth_thermalEOS A),
    (crystal_entropy A hd).ne,volume_crystal,hv,mixed,upstream_rate,
    if_pos (impedance_pos A d).le,false_or]

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.measured_tune
#print axioms Kasumi.Impact.Interface.Germ.reference_heat
#print axioms Kasumi.Impact.Interface.Germ.uniform_equivalent
#print axioms Kasumi.Impact.Interface.Germ.uniform_range
#print axioms Kasumi.Impact.Interface.Germ.uniform_identifiable
