import ImpactQuadraticPure

/-! The two families separate. Every caloric endpoint reduces to one linear solve. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}

variable {K : Subfield ℝ} {z y g : Row} {l m : Line} {a b c d : ℝ}


def constantPath (z y g : Row) := (cut z y).d = 0 ∧ (cut z g).d = 0

theorem same_side (hz : t*|z.d| = z.k) (hy : t*|y.d| = y.k)
    (hs : IsLower z ↔ IsLower y) : (cut z y).d = 0 := by
  change z.k*y.d-y.k*z.d = 0
  rw [←hz,←hy]
  unfold IsLower at hs
  by_cases hp : 0 < z.d
  · rw [abs_of_pos hp,abs_of_pos (hs.mp hp)]
    ring
  rw [abs_of_nonpos (not_lt.mp hp),abs_of_nonpos (not_lt.mp (mt hs.mpr hp))]
  ring

theorem fixed_path (h : constantPath z y g) :
    path z y g u = path z y g 0 := by
  simp only [path,solve,intersect,project,offset,h.1,h.2,zero_mul]

theorem pure_path {w : Weights (Side ι)} (ht : 0 < t) (ha : FitsTable t A)
    (h : Stationary (rows t τ σ A) u r w) (hv : Strict (rows t τ σ A) v) :
    let Z := rows t τ σ A
    constantPath (Z w.i) (Z w.j) (Z w.k) := by
  dsimp only
  rcases one_kind ht ha h hv with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · exact ⟨same_side (row_sign _) (row_sign _) (iff_of_true h₁ h₂),
      same_side (row_sign _) (row_sign _) (iff_of_true h₁ h₃)⟩
  exact ⟨same_side (row_sign _) (row_sign _) (iff_of_false h₁ h₂),
    same_side (row_sign _) (row_sign _) (iff_of_false h₁ h₃)⟩

def node (z y g : Row) : ℝ × Quote :=
  let q := path z y g 0
  (-(eval z 0 q)/z.d,q)

theorem node_eq (hd : z.d ≠ 0) (hs : constantPath z y g)
    (he : eval z u r = 0) (hp : path z y g u = r) :
    node z y g = (u,r) := by
  rw [fixed_path hs] at hp
  simp only [node,hp,Prod.mk.injEq,and_true,div_eq_iff hd]
  unfold eval at he ⊢
  linarith

theorem node_over (hz : rowOver K z) (hy : rowOver K y) (hg : rowOver K g) :
    (node z y g).1 ∈ K ∧ quoteOver K (node z y g).2 := by
  have hk := path_over hz hy hg K.zero_mem
  exact ⟨K.div_mem (K.neg_mem (coef_over hz hk hk).2.2) hz.2.1,hk⟩

theorem endpoint_in_field [Finite ι] (ht : 0 < t) (ha : FitsTable t A)
    (he : Strict (rows t τ σ A) v) (ht' : t ∈ K) (hτ : τ ∈ K) (hσ : σ ∈ K)
    (h : ∀ i, readOver K (A i)) (hb : Boundary (rows t τ σ A) u r) :
    u ∈ K ∧ quoteOver K r := by
  obtain ⟨w,hw,hd,_,hp⟩ := ordered_path ht (observations t τ σ A) he hb
  have hrows := rows_over ht' hτ hσ h
  have hx := node_over (hrows w.i) (hrows w.j) (hrows w.k)
  rw [node_eq hd (pure_path ht ha hw he) hw.ei hp] at hx
  exact hx

theorem rational_search [Fintype ι] [Nonempty ι] (ht : 0 < t) (ha : FitsTable t A)
    (hn : pair τ σ ∉ range (site ∘ A)) (ht' : t ∈ K) (hτ : τ ∈ K) (hσ : σ ∈ K)
    (h : ∀ i, readOver K (A i)) :
    ∃ L H r s, Complete A t τ σ L H ∧ enumerate (rows t τ σ A) = {(L,r),(H,s)} ∧
      L ∈ K ∧ quoteOver K r ∧ H ∈ K ∧ quoteOver K s := by
  obtain ⟨L,H,hc⟩ := solve_table ht ha hn
  obtain ⟨r,s,hr,hs,he⟩ := enumerate_exact ht (observations t τ σ A) hc.solved
  have hm := midpoint hc.solved
  obtain ⟨hl,hg⟩ := endpoint_in_field ht ha hm ht' hτ hσ h hr
  exact ⟨_,_,_,_,hc,he,hl,hg,endpoint_in_field ht ha hm ht' hτ hσ h hs⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.same_side
#print axioms Kasumi.Impact.Envelope.Quadratic.fixed_path
#print axioms Kasumi.Impact.Envelope.Quadratic.pure_path
#print axioms Kasumi.Impact.Envelope.Quadratic.node_eq
#print axioms Kasumi.Impact.Envelope.Quadratic.node_over
#print axioms Kasumi.Impact.Envelope.Quadratic.endpoint_in_field
#print axioms Kasumi.Impact.Envelope.Quadratic.rational_search
