import ImpactQuadraticEnds

/-! Projection coefficients stay in the input subfield, including line and point degeneracies. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}

variable {K : Subfield ℝ} {z y g : Row} {l m : Line} {a b c d : ℝ}


def rowOver (K : Subfield ℝ) (x : Row) :=
  x.e ∈ K ∧ x.d ∈ K ∧ x.a ∈ K ∧ x.b ∈ K ∧ x.k ∈ K

def quoteOver (K : Subfield ℝ) (x : Quote) := x.1 ∈ K ∧ x.2 ∈ K

def lineOver (K : Subfield ℝ) (x : Line) := x.a ∈ K ∧ x.b ∈ K ∧ x.c ∈ K ∧ x.d ∈ K

def readOver (K : Subfield ℝ) (x : Reading) :=
  x.τ ∈ K ∧ x.s ∈ K ∧ x.U ∈ K ∧ x.P ∈ K ∧ x.T ∈ K

theorem two_mem (K : Subfield ℝ) : (2:ℝ) ∈ K := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact K.add_mem K.one_mem K.one_mem

theorem rows_over (ht : t ∈ K) (hτ : τ ∈ K) (hσ : σ ∈ K)
    (h : ∀ i, readOver K (A i)) (i : Side ι) : rowOver K (rows t τ σ A i) := by
  rcases i with ⟨i,q⟩|q
  · obtain ⟨ha,hb,hc,hp,he⟩ := h i
    have h2 := two_mem K
    cases q <;> simp only [rowOver,rows,Sum.elim_inl,Bool.false_eq_true,
      if_false,if_true,lower,upper,supportPlane] <;>
      repeat' first | constructor | assumption | exact K.one_mem | apply K.neg_mem |
        apply K.div_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem
  cases q <;> simp [rowOver,rows,axis,K.one_mem,K.zero_mem]

theorem cut_over (hz : rowOver K z) (hy : rowOver K y) : lineOver K (cut z y) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hz
  obtain ⟨g1,g2,g3,g4,g5⟩ := hy
  simp only [lineOver,cut]
  repeat' first | constructor | assumption | apply K.sub_mem | apply K.mul_mem

theorem offset_over (hl : lineOver K l) (hv : v ∈ K) : offset l v ∈ K :=
  K.neg_mem (K.add_mem hl.2.2.1 (K.mul_mem hl.2.2.2 hv))

theorem solve_over (hl : lineOver K l) (hm : lineOver K m) (hr : quoteOver K r)
    (hv : v ∈ K) : quoteOver K (solve l m r v) := by
  have hx := offset_over hl hv
  have hy := offset_over hm hv
  obtain ⟨h1,h2,_⟩ := hl
  obtain ⟨g1,g2,_⟩ := hm
  obtain ⟨h3,h4⟩ := hr
  unfold solve
  split_ifs <;> simp only [quoteOver,intersect,det,project,coefs] <;>
    repeat' first | constructor | assumption | apply K.div_mem | apply K.neg_mem | apply K.add_mem |
      apply K.sub_mem | apply K.mul_mem | apply K.pow_mem

theorem path_over (hz : rowOver K z) (hy : rowOver K y)
    (hg : rowOver K g) (hv : v ∈ K) : quoteOver K (path z y g v) :=
  solve_over (cut_over hz hy) (cut_over hz hg)
    ⟨K.div_mem hz.2.2.1 hz.2.2.2.2,K.div_mem hz.2.2.2.1 hz.2.2.2.2⟩ hv

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.two_mem
#print axioms Kasumi.Impact.Envelope.Quadratic.rows_over
#print axioms Kasumi.Impact.Envelope.Quadratic.cut_over
#print axioms Kasumi.Impact.Envelope.Quadratic.offset_over
#print axioms Kasumi.Impact.Envelope.Quadratic.solve_over
#print axioms Kasumi.Impact.Envelope.Quadratic.path_over
