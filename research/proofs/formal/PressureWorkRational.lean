import PressureWorkIntegerCG

/-! Common positive integer scales exist on every finite rational input, including zero storage and singular systems. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

def RationalVec {I : Type*} (v : Vec I) := ∃ x : I → ℚ, ∀ i, v i=x i

theorem natural_whole (n : ℕ) : Whole n := ⟨n,by simp⟩
theorem clear_entry (x : ℚ) : Whole ((x.den:ℝ)*x) := by
  refine ⟨x.num,?_⟩
  have he : ((x.num:ℝ)/(x.den:ℝ))=(x:ℝ) := by exact_mod_cast Rat.num_div_den x
  have hd : (x.den:ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  rw [←he,mul_div_cancel₀ _ hd]

theorem common_denominator {I : Type*} [Fintype I] {v : Vec I} (hv : RationalVec v) :
    ∃ n : ℕ, 0 < n ∧ IntegralVec ((n:ℝ) • v) := by
  obtain ⟨x,hx⟩ := hv
  refine ⟨∏ i, (x i).den,prod_pos (fun i _ => (x i).den_pos),?_⟩
  intro i
  rw [Pi.smul_apply,smul_eq_mul,hx,←prod_erase_mul _ _ (mem_univ i),
    Nat.cast_mul,mul_assoc]
  exact whole_mul (natural_whole _) (clear_entry _)
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {p : Vec V} {u : Vec E} (hw : RationalVec g.w) (hs : RationalVec g.s)
  (hu : RationalVec u) (hp : RationalVec p)

omit [Fintype V] in
include hu in
theorem rational_net : RationalVec (B g u) := by
  obtain ⟨a,ha⟩ := hu
  refine ⟨fun i => ∑ e, ((if g.dst e=i then 1 else 0)-(if g.src e=i then 1 else 0))*a e,?_⟩
  intro i
  rw [net,Rat.cast_sum]
  exact sum_congr rfl fun e _ => by simp [degreeWeight,ha]; split_ifs <;> norm_num

include hw hs
theorem common_weights : ∃ n : ℕ, 0 < n ∧ Cleared g n := by
  obtain ⟨n,hn,he⟩ := common_denominator hw
  obtain ⟨m,hm,ht⟩ := common_denominator hs
  refine ⟨m*n,mul_pos hm hn,?_⟩
  rw [Cleared,Nat.cast_mul,mul_smul,mul_comm (m:ℝ),mul_smul]
  exact ⟨lattice_smul (natural_whole _) he,lattice_smul (natural_whole _) ht⟩

include hu hp
omit [Fintype V] in
theorem rational_residual : RationalVec (residual g u p) := by
  obtain ⟨a,ha⟩ := rational_net g hu
  obtain ⟨w,hw'⟩ := hw
  obtain ⟨s,hs'⟩ := hs
  obtain ⟨z,hz⟩ := hp
  have hj : RationalVec (J g p) := by
    refine ⟨fun e => w e*(z (g.dst e)-z (g.src e)),?_⟩
    intro e
    simp [mem_J,grad,hw',hz]
  obtain ⟨b,hb⟩ := rational_net g hj
  exact ⟨fun i => a i-(b i+s i*z i),fun i => by
    simp [residual,applyA,ha,hb,mem_S,hs',hz]⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.natural_whole
#print axioms Kasumi.PressureWork.clear_entry
#print axioms Kasumi.PressureWork.common_denominator
#print axioms Kasumi.PressureWork.rational_net
#print axioms Kasumi.PressureWork.common_weights
#print axioms Kasumi.PressureWork.rational_residual
