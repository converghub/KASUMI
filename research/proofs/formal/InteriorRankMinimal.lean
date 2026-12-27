import InteriorRankMissing

/-! A common positive neighborhood works simultaneously for all rank subsets. Width zero and large widths are separate regimes. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {S : Set (Fin n)}

theorem small_exact (hn : 3≤n) : ∃ D : ℝ, 0<D ∧ ∀ d∈Ioc (0:ℝ) D,
    ∀ S : Set (Fin n), Retains S d ↔ middle n⊆S := by
  have he := eventually_all.mpr (fun i : Fin n => small_forces i)
  obtain ⟨D,hD,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  exact ⟨D,hD,fun d hd S =>
    ⟨fun hs i hi => h hd i S hs hi,all_widths hn hd.1.le⟩⟩

theorem uniform_exact (hn : 3≤n) :
    (∀ d : ℝ, 0≤d → Retains S d) ↔ middle n⊆S := by
  obtain ⟨D,hD,h⟩ := small_exact hn
  exact ⟨fun hs => (h D ⟨hD,le_rfl⟩ S).mp (hs D hD.le),
    fun hi _ hd => all_widths hn hd hi⟩

theorem uniform_decisions (hn : 3≤n) :
    (∀ d : ℝ, 0≤d → ∀ (W : Type) (P : (Fin n → ℝ) → W → Prop),
      SymmetricGoal P → (Raw d P ↔ Reduced S d P)) ↔ middle n⊆S := by
  rw [←uniform_exact hn]
  exact ⟨fun h d hd => (universal_iff hd).mp (h d hd),fun h d hd => (universal_iff hd).mpr (h d hd)⟩

theorem indistinct (hn : 3≤n) : ∃ f g : Fin n → ℝ, Pairing f g ∧ f≠g := by
  obtain ⟨f,_,hh⟩ := isolated_rank (second_inside hn).1
  obtain ⟨d,hd,g,hg,hg',_⟩ :=
    ((eventually_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))).and hh).exists
  have ht : 0<d := hd
  refine ⟨f,g,hg,fun he => ?_⟩
  rw [he,travel,sub_self,abs_zero] at hg'
  linarith only [ht,hg']

theorem zero_exact (hn : 3≤n) : Retains S 0 ↔ S.Nonempty := by
  refine ⟨?_,zero_width⟩
  intro hs
  by_contra he
  obtain ⟨f,g,hg,hu⟩ := indistinct hn
  have hv := hs f g hg.1.1.monotone hg.2.1.1.monotone (inside_box hg.1)
    (inside_box hg.2.1) hg.2.2 (fun i hi => (he ⟨i,hi⟩).elim)
  apply hu
  funext i
  simpa only [travel,mul_zero,abs_nonpos_iff,sub_eq_zero] using hv i

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.small_exact
#print axioms Kasumi.InteriorRank.uniform_exact
#print axioms Kasumi.InteriorRank.uniform_decisions
#print axioms Kasumi.InteriorRank.indistinct
#print axioms Kasumi.InteriorRank.zero_exact
