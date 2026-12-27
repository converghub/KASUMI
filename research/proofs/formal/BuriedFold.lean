import BuriedSupports

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

open Real
variable (a : Range) (N : ℕ)

def node (j : ℕ) := midpoint a + (-span a)*cos (j*π/N)
def innerNodes := (Finset.Ioo 0 N).image (node a N)

theorem node_low : node a N 0 = a.lo := by
  simp [node,midpoint,span]
  ring

theorem node_high (hn : 0 < N) : node a N N = a.hi := by
  rw [node,mul_div_cancel_left₀ _ (by positivity),cos_pi,midpoint,span]
  ring

theorem folded (j : ℕ) (hj : j ≤ 2*N) (hn : 0 < N) :
    node a N (2*N-j) = node a N j := by
  have he : ((2*N-j:ℕ):ℝ)*π/N = 2*π-j*π/N := by
    rw [Nat.cast_sub hj,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [node,node,he,cos_two_pi_sub]

theorem inner_node (j : ℕ) (hj : j ≤ 2*N) (hn : 0 < N)
    (h : node a N j ∈ Ioo a.lo a.hi) : node a N j ∈ innerNodes a N := by
  have he (k : ℕ) (hk : k ≤ N) (hm : node a N k ∈ Ioo a.lo a.hi) :
      node a N k ∈ innerNodes a N := by
    apply Finset.mem_image_of_mem
    rw [Finset.mem_Ioo]
    have h0 : k ≠ 0 := by
      rintro rfl
      exact hm.1.ne (node_low a N).symm
    have h1 : k ≠ N := by
      rintro rfl
      exact hm.2.ne (node_high a _ hn)
    omega
  by_cases hv : j ≤ N
  · exact he _ hv h
  rw [←folded a N j hj hn] at h ⊢
  exact he _ (by omega) h

theorem node_support (hn : 0 < N) (p : ℝ)
    (hp : p ∈ (ringTrain a N 0).points ++ (ringTrain a N π).points)
    (hr : p ∈ Ioo a.lo a.hi) : p ∈ innerNodes a N := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    have he : midpoint a + -span a*cos (theta N 0 j.val) = node a N (2*j.val) := by
      unfold node theta
      push_cast
      ring_nf
    rw [he] at hr ⊢
    exact inner_node a N _ (by omega) hn hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  have he : midpoint a + -span a*cos (theta N π j.val) = node a N (2*j.val+1) := by
    unfold node theta
    push_cast
    ring_nf
  rw [he] at hr ⊢
  exact inner_node a N _ (by omega) hn hr

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.node_low
#print axioms Kasumi.Buried.Extremal.node_high
#print axioms Kasumi.Buried.Extremal.folded
#print axioms Kasumi.Buried.Extremal.inner_node
#print axioms Kasumi.Buried.Extremal.node_support
