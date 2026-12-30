import ImpactQuadraticField

/-! One square root over the data field suffices for each endpoint and both of its prices. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}

variable {K : Subfield ℝ} {z y g : Row} {l m : Line} {a b c d : ℝ}


def Form (K : Subfield ℝ) (d x : ℝ) := ∃ a ∈ K, ∃ b ∈ K, x = a+b*Real.sqrt d

def OneRoot (K : Subfield ℝ) (u : ℝ) (r : Quote) :=
  ∃ d ∈ K, 0 ≤ d ∧ Form K d u ∧ Form K d r.1 ∧ Form K d r.2

theorem root_over (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (h : u ∈ roots a b c) : ∃ d ∈ K, 0 ≤ d ∧ Form K d u := by
  unfold roots at h
  split at h
  · split at h
    · simp at h
    rw [Finset.mem_singleton] at h
    exact ⟨0,K.zero_mem,le_rfl,_,K.div_mem (K.neg_mem hc) hb,0,K.zero_mem,by simpa using h⟩
  split at h
  · rename_i hd
    have h4 : (4:ℝ) ∈ K := by
      rw [show (4:ℝ) = 2*2 by norm_num]
      exact K.mul_mem (two_mem K) (two_mem K)
    have hD := K.sub_mem (K.pow_mem hb 2) (K.mul_mem (K.mul_mem h4 ha) hc)
    have ht := K.mul_mem (two_mem K) ha
    refine ⟨discrim a b c,hD,hd,_,K.div_mem (K.neg_mem hb) ht,?_⟩
    rw [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨_,K.div_mem K.one_mem ht,by ring⟩
    · exact ⟨_,K.div_mem (K.neg_mem K.one_mem) ht,by ring⟩
  simp at h

theorem linear_over (ha : a ∈ K) (hb : b ∈ K) (h : Form K d u) :
    Form K d (a+b*u) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  exact ⟨_,K.add_mem ha (K.mul_mem hb hx),_,K.mul_mem hb hy,by ring⟩

theorem coef_over (hz : rowOver K z) (hr : quoteOver K r) (hs : quoteOver K s) :
    pa z s ∈ K ∧ pb z r s ∈ K ∧ pc z r ∈ K := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hz
  obtain ⟨h6,h7⟩ := hr
  obtain ⟨h8,h9⟩ := hs
  have h0 := K.zero_mem
  have ha := two_mem K
  simp only [pa,pb,pc,normSq,gx,gy,eval,sq]
  repeat' first | constructor | assumption | apply K.neg_mem | apply K.div_mem |
    apply K.add_mem | apply K.mul_mem

theorem candidate_over (hz : rowOver K z) (hy : rowOver K y)
    (hg : rowOver K g) (hu : u ∈ candidates z y g) :
    OneRoot K u (path z y g u) := by
  have hr := path_over hz hy hg K.zero_mem
  have hh := path_over hz hy hg K.one_mem
  have hs : quoteOver K (path z y g 1 - path z y g 0) :=
    ⟨K.sub_mem hh.1 hr.1,K.sub_mem hh.2 hr.2⟩
  obtain ⟨ha,hb,hc⟩ := coef_over hz hr hs
  obtain ⟨d,hd,hd',h⟩ := root_over ha hb hc hu
  rw [path_affine]
  exact ⟨d,hd,hd',h,linear_over hr.1 hs.1 h,linear_over hr.2 hs.2 h⟩

theorem endpoint_over [Finite ι] (ht : 0 < t) (hz : Curvature t Z)
    (he : Strict Z v) (hk : ∀ i, rowOver K (Z i)) (h : Boundary Z u r) :
    OneRoot K u r := by
  obtain ⟨p,hp,_,rfl⟩ := test_complete ht hz he h
  exact candidate_over (hk _) (hk _) (hk _) hp

theorem measured_over [Finite ι] [Nonempty ι] (ht : 0 < t)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (ht' : t ∈ K) (hτ : τ ∈ K) (hσ : σ ∈ K)
    (h : ∀ i, readOver K (A i)) :
    ∃ L H r s, Complete A t τ σ L H ∧
      Boundary (rows t τ σ A) L r ∧ Boundary (rows t τ σ A) H s ∧
      OneRoot K L r ∧ OneRoot K H s := by
  obtain ⟨L,H,hc⟩ := solve_table ht ha hn
  obtain ⟨⟨r,hr⟩,s,hs⟩ := endpoints hc.solved
  have hz := observations t τ σ A
  have he := midpoint hc.solved
  have hk := rows_over ht' hτ hσ h
  exact ⟨L,H,r,s,hc,hr,hs,endpoint_over ht hz he hk hr,endpoint_over ht hz he hk hs⟩

def rationals := (Rat.castHom ℝ).fieldRange

theorem rational_iff {x : ℝ} : x ∈ rationals ↔ ∃ q : ℚ, (q : ℝ) = x :=
  RingHom.mem_fieldRange

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.root_over
#print axioms Kasumi.Impact.Envelope.Quadratic.linear_over
#print axioms Kasumi.Impact.Envelope.Quadratic.coef_over
#print axioms Kasumi.Impact.Envelope.Quadratic.candidate_over
#print axioms Kasumi.Impact.Envelope.Quadratic.endpoint_over
#print axioms Kasumi.Impact.Envelope.Quadratic.measured_over
#print axioms Kasumi.Impact.Envelope.Quadratic.rational_iff
