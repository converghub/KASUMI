import PressureWorkPotential

/-! Test fields may touch whenever the neighboring values have the same sign. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

def incident (e : E) (i : V) : ℝ :=
  (if g.dst e=i then 1 else 0)+(if g.src e=i then 1 else 0)
def degree (i : V) := ∑ e, incident g e i
def row (i : V) := (∑ e, incident g e i*g.w e)+g.s i
def Coherent (v : Vec V) := ∀ e, 0 ≤ v (g.src e)*v (g.dst e)
def Independent (c : Finset V) :=
  ∀ e, g.src e ∈ c → g.dst e ∈ c → g.src e=g.dst e
def Supported (v : Vec V) (c : Finset V) := ∀ i, i ∉ c → v i=0

omit [Fintype V] [Fintype E] in
theorem singleton_color (i : V) : Independent g {i} := by
  intro e h₁ h₂
  exact (mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm

omit [Fintype V] [Fintype E] in
theorem color_coherent {v : Vec V} {c : Finset V}
    (hc : Independent g c) (hv : Supported v c) : Coherent g v := by
  intro e
  by_cases hs : g.src e ∈ c
  · by_cases ht : g.dst e ∈ c
    · rw [hc e hs ht]; exact mul_self_nonneg _
    rw [hv _ ht,mul_zero]
  rw [hv _ hs,zero_mul]

omit [Fintype V] [Fintype E] in
theorem incident_nn (e : E) (i : V) : 0 ≤ incident g e i := by
  unfold incident
  split_ifs <;> norm_num

omit [Fintype V] [Fintype E] in
theorem signed_incidence (e : E) (i : V) : |degreeWeight g e i| ≤ incident g e i := by
  unfold incident degreeWeight
  split_ifs <;> norm_num

omit [Fintype E] in
theorem redistribute (e : E) (v : Vec V) :
    ∑ i, incident g e i * v i = v (g.dst e)+v (g.src e) := by
  simp [incident,add_mul,ite_mul,sum_add_distrib]

theorem row_formula (v : Vec V) :
    ∑ i, row g i*(v i)^2 = energy g v + 2*∑ e, g.w e*v (g.src e)*v (g.dst e) := by
  rw [expanded,sq_sum,sq_sum,add_right_comm]
  simp only [row,add_mul,sum_add_distrib,sum_mul]
  congr 1
  rw [sum_comm,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_assoc]
  rw [redistribute g e (fun i => g.w e*(v i)^2),grad]
  ring

theorem row_bound {v : Vec V} (hv : Coherent g v) :
    energy g v ≤ ∑ i, row g i*(v i)^2 := by
  rw [row_formula]
  refine le_add_of_nonneg_right (mul_nonneg zero_le_two (sum_nonneg ?_))
  exact fun e _ => by rw [mul_assoc]; exact mul_nonneg (w_nn g e) (hv e)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.singleton_color
#print axioms Kasumi.PressureWork.color_coherent
#print axioms Kasumi.PressureWork.incident_nn
#print axioms Kasumi.PressureWork.signed_incidence
#print axioms Kasumi.PressureWork.redistribute
#print axioms Kasumi.PressureWork.row_formula
#print axioms Kasumi.PressureWork.row_bound
