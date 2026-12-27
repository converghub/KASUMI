import OpticPlan

/-! This target-specific degree is optimal against every finite portfolio of shifted powers with the same absolute error on each normalized mean. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
variable (h : Trial a N b δ τ R v)

variable {ι : Type}
def network (N : ℕ) (a : Range) (K : ι → ℕ) (S : ι → ℝ) (e : ℝ) (i : ι) : Channel ℝ :=
  ⟨K i,S i,tolerance N (K i) (S i) (a.hi-a.lo) e⟩

theorem network_ok (N : ℕ) (a : Range) (K : ι → ℕ) {S : ι → ℝ}
    (hS : ∀ i, 0≤S i) (h₁ : 0≤e) :
    Valid (network N a K S e) :=
  ⟨hS,fun i => tolerance_nn _ _ (hS i) (sub_nonneg.mpr a.valid) h₁⟩

theorem singleton (N i : ℕ) (a : Range) (s e t : ℝ) :
    Transfer.radius a N (network N a (fun _ : Unit => i) (single s) e) t=oneRadius a N i s e t := rfl

theorem joint_best [Finite ι] [Nonempty ι] (hn : 2≤N) (a : Range) (K : ι → ℕ)
    {S : ι → ℝ} (hS : ∀ i, 0≤S i) (h₁ : 0≤e) :
    ∃ i, ∀ t, Transfer.radius a N (network N a K S e) t=oneRadius a N (K i) (S i) e t := by
  have hs := network_ok N a K hS h₁
  exact best hn (channels hs a N) (e:=errors (network N a K S e)) hs.error

include h
theorem design [Finite ι] [Nonempty ι] (K : ι → ℕ) {S : ι → ℝ}
    (hS : ∀ i, 0≤S i) (h₁ : 0≤e) (he : Terminates N b δ τ R)
    (hnet : Transfer.radius a N (network N a K S e) τ≤(R:ℝ)) :
    oneRadius a N (degree N b δ τ R he) 0 e τ≤(R:ℝ) := by
  obtain ⟨i,hi⟩ := joint_best h.order a K hS h₁
  rw [hi] at hnet
  exact shift_optimal h he (hS i) h₁ hnet

theorem exact_frontier (h₁ : 0≤e) (he : Terminates N b δ τ R) :
    (∃ (m : ℕ) (K : Fin (m+1) → ℕ) (S : Fin (m+1) → ℝ),
      (∀ i, 0≤S i) ∧ Transfer.radius a N (network N a K S e) τ≤(R:ℝ)) ↔
      e≤allowance N (degree N b δ τ R he) (percent a v) := by
  have hc := choice h he
  have hf := pure_power h.order hc.start h₁ h.time ⟨h.left.le,h.right.le⟩ h.right
  rw [←h.target] at hf
  refine ⟨fun ⟨_,K,_,hs,hh⟩ => hf.mp (design h K hs h₁ he hh),fun ha => ?_⟩
  let k := degree N b δ τ R he
  obtain ⟨i,hi⟩ := joint_best h.order a (fun _ : Fin 1 => k)
    (S:=fun _ => 0) (fun _ => le_rfl) h₁
  exact ⟨0,fun _ => k,fun _ => 0,fun _ => le_rfl,(hi τ).trans_le (hf.mpr ha)⟩

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.network_ok
#print axioms Kasumi.Buried.Moment.Higher.Optic.singleton
#print axioms Kasumi.Buried.Moment.Higher.Optic.joint_best
#print axioms Kasumi.Buried.Moment.Higher.Optic.design
#print axioms Kasumi.Buried.Moment.Higher.Optic.exact_frontier
