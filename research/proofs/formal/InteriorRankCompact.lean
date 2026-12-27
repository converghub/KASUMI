import InteriorRankRectangle

/-! The compact set of all pairs indistinguishable by a selected subset of ranks and the lower moments. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def domain (n : ℕ) : Set (Fin n → ℝ) := {f | Monotone f ∧ Boxed f}

def family (S : Set (Fin n)) (d : ℝ) :=
  (domain n ×ˢ domain n) ∩ {p | moments p.1=moments p.2} ∩ {p | Edge S d p.1 p.2}

def Ambiguous (S : Set (Fin n)) (d : ℝ) (f g : Fin n → ℝ) := (f,g)∈family S d

theorem closed_order (n : ℕ) : IsClosed {f : Fin n → ℝ | Monotone f} := by
  have he : {f : Fin n → ℝ | Monotone f}=
      ⋂ i, ⋂ j, ⋂ (_ : i≤j), {f : Fin n → ℝ | f i≤f j} := by
    ext f
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    exact ⟨fun h _ _ h₁ => h h₁,fun h _ _ h₁ => h _ _ h₁⟩
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply _) (continuous_apply _)

theorem compact_domain (n : ℕ) : IsCompact (domain n) := by
  have he : domain n=Set.univ.pi (fun _ : Fin n => Icc (0:ℝ) 1) ∩ {f | Monotone f} := by
    ext f
    simp only [domain,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_pi,Set.mem_univ,
      forall_true_left,Boxed,and_comm]
  rw [he]
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right (closed_order n)

theorem continuous_powers (n : ℕ) : Continuous (moments (n:=n)) :=
  continuous_pi fun i => continuous_finset_sum _ fun j _ => (continuous_apply j).pow i.val

theorem closed_edge (S : Set (Fin n)) (d : ℝ) :
    IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | Edge S d p.1 p.2} := by
  have he : {p : (Fin n → ℝ) × (Fin n → ℝ) | Edge S d p.1 p.2}=
      ⋂ i∈S, {p | |p.1 i-p.2 i|≤2*d} := by ext; simp [Edge,travel]
  rw [he]
  exact isClosed_biInter fun i _ =>
    isClosed_le (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).abs continuous_const

theorem compact_pairs (S : Set (Fin n)) (d : ℝ) : IsCompact (family S d) :=
  (((compact_domain n).prod (compact_domain n)).inter_right
    (isClosed_eq ((continuous_powers n).comp continuous_fst)
      ((continuous_powers n).comp continuous_snd))).inter_right (closed_edge S d)

theorem domain_zero (n : ℕ) : (0 : Fin n → ℝ)∈domain n :=
  ⟨fun _ _ _ => le_rfl,fun _ => ⟨le_rfl,zero_le_one⟩⟩

theorem nonempty_pairs (S : Set (Fin n)) (hd : 0≤d) : (family S d).Nonempty := by
  refine ⟨(0,0),⟨⟨domain_zero _,domain_zero _⟩,rfl⟩,fun i _ => ?_⟩
  simpa [travel] using mul_nonneg (by norm_num : (0:ℝ)≤2) hd

theorem pair_iff {S : Set (Fin n)} : Ambiguous S d f g ↔
    Monotone f ∧ Monotone g ∧ Boxed f ∧ Boxed g ∧ moments f=moments g ∧ Edge S d f g := by
  simp only [Ambiguous,family,domain,Set.mem_inter_iff,Set.mem_prod,Set.mem_setOf_eq]
  tauto

theorem same_pairs {S : Set (Fin n)} (h : Retains S d) : family S d=family Set.univ d := by
  ext ⟨f,g⟩
  change Ambiguous S d f g ↔ Ambiguous Set.univ d f g
  rw [pair_iff,pair_iff]
  exact ⟨fun ⟨hf,hg,hx,hy,hm,he⟩ => ⟨hf,hg,hx,hy,hm,fun i _ => h f g hf hg hx hy hm he i⟩,
    fun ⟨hf,hg,hx,hy,hm,he⟩ => ⟨hf,hg,hx,hy,hm,fun i _ => he i (Set.mem_univ _)⟩⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.closed_order
#print axioms Kasumi.InteriorRank.compact_domain
#print axioms Kasumi.InteriorRank.continuous_powers
#print axioms Kasumi.InteriorRank.closed_edge
#print axioms Kasumi.InteriorRank.compact_pairs
#print axioms Kasumi.InteriorRank.domain_zero
#print axioms Kasumi.InteriorRank.nonempty_pairs
#print axioms Kasumi.InteriorRank.pair_iff
#print axioms Kasumi.InteriorRank.same_pairs
