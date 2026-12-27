import FiveTerms
import Mathlib.Tactic.FieldSimp

/-! Finite phase conversion in a fixed cell, arbitrary finite velocity dimension.
An entry d i j is a donor mass from i going to j. The diagonal represents
retention. Thermal offsets q and stiffening pressures L belong to the phase
labels, so changing the destination changes the sensible heat balance. -/
noncomputable section
namespace Kasumi.PhaseTransfer
open Finset
variable {I A : Type*} [Fintype I] [Fintype A]

def old (d : I → I → ℝ) (i : I) := ∑ j, d i j
def new (d : I → I → ℝ) (j : I) := ∑ i, d i j
def carry (d : I → I → ℝ) (y : I → ℝ) (j : I) := ∑ i, d i j * y i
def mean (d : I → I → ℝ) (v : I → A → ℝ) (j : I) (a : A) :=
  carry d (fun i => v i a) j / new d j
def kin (v : A → ℝ) := ∑ a, (v a)^2/2
def mixing (d : I → I → ℝ) (v : I → A → ℝ) (j : I) :=
  ∑ i, d i j * kin (v i - mean d v j)

variable (d : I → I → ℝ) (v : I → A → ℝ)
theorem total_mass : (∑ j, new d j) = ∑ i, old d i := by
  unfold new old
  rw [sum_comm]

theorem partition (h : ∀ i j, 0 ≤ d i j) (h₁ : (∑ i, old d i) = 1) :
    (∑ j, new d j) = 1 ∧ ∀ j, 0 ≤ new d j ∧ new d j ≤ 1 := by
  have hn (j : I) : 0 ≤ new d j := sum_nonneg fun i _ => h i j
  have ht := (total_mass d).trans h₁
  exact ⟨ht,fun j => ⟨hn j,(single_le_sum (f:=new d) (fun i _ => hn i) (mem_univ j)).trans_eq ht⟩⟩

theorem sum_carry (y : I → ℝ) : (∑ j, carry d y j) = ∑ i, old d i * y i := by
  simp only [carry,old,sum_mul]
  rw [sum_comm]

theorem new_nonneg (h : ∀ i j, 0 ≤ d i j) (j : I) : 0 ≤ new d j :=
  sum_nonneg fun i _ => h i j

omit [Fintype A] in
theorem col (h : ∀ i j, 0 ≤ d i j) (j : I) (a : A) :
    new d j * mean d v j a = carry d (fun i => v i a) j := by
  by_cases hz : new d j = 0
  · have hn (i : I) : d i j = 0 :=
      le_antisymm ((single_le_sum (f:=fun k => d k j) (fun k _ => h k j) (mem_univ i)).trans_eq hz)
        (h i j)
    simp [hz,carry,hn]
  rw [mean,mul_div_cancel₀ _ hz]

omit [Fintype A] in
theorem momentum (h : ∀ i j, 0 ≤ d i j) (a : A) :
    (∑ j, new d j * mean d v j a) = ∑ i, old d i * v i a := by
  simp_rw [col d v h]
  exact sum_carry d _

theorem mix_nonneg (h : ∀ i j, 0 ≤ d i j) (j : I) :
    0 ≤ mixing d v j :=
  sum_nonneg fun i _ => mul_nonneg (h i j)
    (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))

omit [Fintype A] in
theorem variance_scalar (h : ∀ i j, 0 ≤ d i j) (j : I) (a : A) :
    (∑ i, d i j * ((v i a - mean d v j a)^2 / 2)) + new d j * ((mean d v j a)^2 / 2) =
      ∑ i, d i j * ((v i a)^2 / 2) := by
  let u := mean d v j a
  have he :
      (∑ i, d i j * ((v i a - u)^2 / 2)) =
      (∑ i, d i j * ((v i a)^2 / 2)) - carry d (fun i => v i a) j * u +
        new d j * (u^2/2) := by
    simp only [carry,new,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold u at he
  rw [he,←col d v h j a]
  ring

theorem variance (h : ∀ i j, 0 ≤ d i j) (j : I) :
    mixing d v j + new d j * kin (mean d v j) = carry d (fun i => kin (v i)) j := by
  simp only [kin,mixing,carry,mul_sum,Pi.sub_apply]
  rw [sum_comm,←sum_add_distrib,sum_comm (f:=fun i a => d i j * (v i a ^ 2 / 2))]
  exact sum_congr rfl fun a _ => variance_scalar d v h j a

theorem kinetic_loss (h : ∀ i j, 0 ≤ d i j) :
    (∑ i, old d i * kin (v i)) - (∑ j, new d j * kin (mean d v j)) =
      ∑ j, mixing d v j := by
  rw [←sum_carry d (fun i => kin (v i)),←sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [←variance d v h j]; ring

def heat (H : I → I → ℝ) (j : I) := new H j - old H j
def latent (d : I → I → ℝ) (q : I → ℝ) (j : I) :=
  ∑ i, d i j * (q i - q j)

theorem heat_cancel (H : I → I → ℝ) : (∑ j, heat H j) = 0 := by
  simp only [heat,sum_sub_distrib,total_mass,sub_self]

theorem latent_eq (q : I → ℝ) (j : I) :
    latent d q j = carry d q j - new d j*q j := by
  simp only [latent,carry,new,mul_sub,sum_sub_distrib,sum_mul]

theorem latent_cancel (q : I → ℝ) :
    (∑ j, latent d q j) = (∑ i, old d i*q i) - ∑ j, new d j*q j := by
  simp only [latent_eq,sum_sub_distrib,sum_carry]

/-- A finite conversion event. Volumes also have a transport matrix,
independent of mass. Pressure here denotes the common interfacial work
coefficient. The additive supply is an extensive energy per recipient. -/
structure Cell (I A : Type*) where
  mass : I → I → ℝ
  volume : I → I → ℝ
  V : ℝ
  pressure : ℝ
  velocity : I → A → ℝ
  cv : I → ℝ
  T : I → ℝ
  q : I → ℝ
  L : I → ℝ
  exchange : I → I → ℝ

variable (c : Cell I A) (s : I → ℝ)
def sensible (i : I) := c.cv i*c.T i
def storage (α : I → ℝ) (i : I) := c.V * α i * c.L i
def volumeWork (j : I) := -(c.V*c.pressure)*(new c.volume j-old c.volume j)
def source (j : I) :=
  carry c.mass (sensible c) j + mixing c.mass c.velocity j + latent c.mass c.q j +
  heat c.exchange j + volumeWork c j +
  (storage c (old c.volume) j - storage c (new c.volume) j) + s j
def afterT (j : I) := source c s j / (new c.mass j * c.cv j)
def internal (m α T : I → ℝ) (i : I) :=
  m i*(c.cv i*T i+c.q i) + storage c α i
def beforeU (i : I) := internal c (old c.mass) (old c.volume) c.T i
def afterU (j : I) := internal c (new c.mass) (new c.volume) (afterT c s) j
def beforeK (i : I) := old c.mass i * kin (c.velocity i)
def afterK (j : I) := new c.mass j * kin (mean c.mass c.velocity j)
def beforeE (i : I) := beforeU c i + beforeK c i
def afterE (j : I) := afterU c s j + afterK c j
def loss := ∑ j, mixing c.mass c.velocity j
def internalGain := (∑ j, afterU c s j) - (∑ i, beforeU c i)

structure Physical (c : Cell I A) : Prop where
  transfers : ∀ i j, 0 ≤ c.mass i j
  fractions : ∀ i j, 0 ≤ c.volume i j
  total : (∑ i, old c.volume i) = 1
  volume : 0 < c.V
  cv : ∀ j, 0 < c.cv j
  pressure : ∀ j, 0 ≤ c.L j
  oldT : ∀ j, 0 < c.T j
  oldM : ∀ j, 0 < old c.mass j
  oldV : ∀ j, 0 < old c.volume j
  newM : ∀ j, 0 < new c.mass j
  newV : ∀ j, 0 < new c.volume j

def accepts : Prop := ∀ j, 0 < source c s j

omit [Fintype A] in
theorem work_cancel : (∑ j, volumeWork c j) = 0 := by
  simp only [volumeWork,←mul_sum,sum_sub_distrib,total_mass,sub_self,mul_zero]

omit [Fintype A] in
theorem fractions (h : Physical c) :
    (∑ j, new c.volume j) = 1 ∧ ∀ j, 0 < new c.volume j ∧ new c.volume j ≤ 1 := by
  have hf := partition c.volume h.fractions h.total
  exact ⟨hf.1,fun j => ⟨h.newV j,(hf.2 j).2⟩⟩

theorem thermal_guard (h : Physical c) :
    accepts c s ↔ ∀ j, 0 < afterT c s j := by
  unfold accepts afterT
  exact forall_congr' fun j => (div_pos_iff_of_pos_right (mul_pos (h.newM j) (h.cv j))).symm

theorem latent_threshold (h : Physical c) (j : I) :
    0 < afterT c s j ↔
    (∑ i, c.mass i j * (c.q j-c.q i)) + c.V*(c.pressure+c.L j)*(new c.volume j-old c.volume j)
      < carry c.mass (sensible c) j + mixing c.mass c.velocity j + heat c.exchange j + s j := by
  have hn : (∑ i, c.mass i j*(c.q j-c.q i)) = -latent c.mass c.q j := by
    rw [latent,←sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [afterT,div_pos_iff_of_pos_right (mul_pos (h.newM j) (h.cv j)),hn]
  unfold source volumeWork storage
  constructor <;> intro hh <;> linarith only [hh]

theorem temperature_eos (h : Physical c) (j : I) :
    new c.mass j * (c.cv j*afterT c s j) = source c s j := by
  rw [afterT,←mul_assoc,mul_div_cancel₀ _ (mul_pos (h.newM j) (h.cv j)).ne']

theorem local_internal (h : Physical c) (j : I) :
    afterU c s j = carry c.mass (sensible c) j + carry c.mass c.q j +
    storage c (old c.volume) j + mixing c.mass c.velocity j + heat c.exchange j +
    volumeWork c j + s j := by
  rw [afterU,internal,mul_add,temperature_eos c s h,source,latent_eq]
  ring

theorem local_energy (h : Physical c) (j : I) :
    afterE c s j =
    carry c.mass (fun i => sensible c i + c.q i + kin (c.velocity i)) j +
      storage c (old c.volume) j + heat c.exchange j + volumeWork c j + s j := by
  have hh := variance c.mass c.velocity h.transfers j
  rw [afterE,local_internal c s h,afterK]
  simp only [carry,mul_add,sum_add_distrib] at hh ⊢
  linarith only [hh]

theorem gain (h : Physical c) :
    internalGain c s = loss c + ∑ j, s j := by
  simp only [internalGain,local_internal c s h,sum_add_distrib,sum_carry,heat_cancel,
    work_cancel,beforeU,internal,mul_add,sensible,loss]
  ring

theorem loss_nonneg (h : Physical c) : 0 ≤ loss c :=
  sum_nonneg fun j _ => mix_nonneg c.mass c.velocity h.transfers j

theorem energy (h : Physical c) :
    (∑ j, afterE c s j) = (∑ i, beforeE c i) + ∑ j, s j := by
  have hu := gain c s h
  have hk := kinetic_loss c.mass c.velocity h.transfers
  unfold internalGain loss at hu
  simp only [afterE,beforeE,sum_add_distrib,afterK,beforeK]
  linarith only [hu,hk]

theorem invariant (h : Physical c) (ok : accepts c s) :
    (∑ j, new c.mass j) = (∑ i, old c.mass i) ∧
    (∑ j, new c.volume j) = 1 ∧
    (∀ a, (∑ j, new c.mass j * mean c.mass c.velocity j a) =
      ∑ i, old c.mass i * c.velocity i a) ∧
    (∀ j, 0 < afterT c s j) ∧
    (∑ j, afterE c s j) = (∑ i, beforeE c i) + ∑ j, s j ∧
    internalGain c s = loss c + ∑ j, s j ∧ 0 ≤ loss c :=
  ⟨total_mass c.mass,(fractions c h).1,momentum c.mass c.velocity h.transfers,
    (thermal_guard c s h).mp ok,energy c s h,gain c s h,loss_nonneg c h⟩

end Kasumi.PhaseTransfer
#print axioms Kasumi.PhaseTransfer.total_mass
#print axioms Kasumi.PhaseTransfer.partition
#print axioms Kasumi.PhaseTransfer.sum_carry
#print axioms Kasumi.PhaseTransfer.new_nonneg
#print axioms Kasumi.PhaseTransfer.col
#print axioms Kasumi.PhaseTransfer.momentum
#print axioms Kasumi.PhaseTransfer.mix_nonneg
#print axioms Kasumi.PhaseTransfer.variance_scalar
#print axioms Kasumi.PhaseTransfer.variance
#print axioms Kasumi.PhaseTransfer.kinetic_loss
#print axioms Kasumi.PhaseTransfer.heat_cancel
#print axioms Kasumi.PhaseTransfer.latent_eq
#print axioms Kasumi.PhaseTransfer.latent_cancel
#print axioms Kasumi.PhaseTransfer.work_cancel
#print axioms Kasumi.PhaseTransfer.fractions
#print axioms Kasumi.PhaseTransfer.thermal_guard
#print axioms Kasumi.PhaseTransfer.latent_threshold
#print axioms Kasumi.PhaseTransfer.temperature_eos
#print axioms Kasumi.PhaseTransfer.local_internal
#print axioms Kasumi.PhaseTransfer.local_energy
#print axioms Kasumi.PhaseTransfer.gain
#print axioms Kasumi.PhaseTransfer.loss_nonneg
#print axioms Kasumi.PhaseTransfer.energy
#print axioms Kasumi.PhaseTransfer.invariant
