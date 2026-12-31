import ImpactEnvelopeClosed

/-! Quadratic slacks affine in the unknown energy, including the two coordinate bounds. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace


structure Row where
  e : ℝ
  d : ℝ
  a : ℝ
  b : ℝ
  k : ℝ

def normSq (r : Quote) := r.1^2+r.2^2

def eval (z : Row) (u : ℝ) (r : Quote) :=
  z.e + z.d*u + z.a*r.1 + z.b*r.2 - z.k/2 * normSq r
def gx (z : Row) (r : Quote) := z.a - z.k*r.1
def gy (z : Row) (r : Quote) := z.b - z.k*r.2

def lower (t τ s : ℝ) (x : Reading) : Row :=
  ⟨-supportPlane x τ s - t/2*(x.P^2+x.T^2),1,t*x.P,t*x.T,t⟩

def upper (t τ s : ℝ) (x : Reading) : Row :=
  ⟨x.U - t/2*(x.P^2+x.T^2),-1,t*x.P+x.τ-τ,t*x.T+s-x.s,t⟩

def axis (i : Bool) : Row :=
  if i then ⟨0,0,0,1,0⟩ else ⟨0,0,1,0,0⟩

abbrev Side (ι : Type*) := (ι × Bool) ⊕ Bool
def rows {ι : Type*} (t τ s : ℝ) (A : ι → Reading) : Side ι → Row :=
  Sum.elim (fun z => if z.2 then upper t τ s (A z.1) else lower t τ s (A z.1)) axis

variable {ι : Type*} {A : ι → Reading} {t τ s u : ℝ} {r : Quote} {f : Plane → ℝ}

theorem lower_eval (x : Reading) :
    eval (lower t τ s x) u r = u - (supportPlane x τ s + penalty t r.1 r.2 x.P x.T) := by
  unfold eval lower normSq penalty
  dsimp
  ring

theorem upper_eval (x : Reading) :
    eval (upper t τ s x) u r =
      x.U - (u-r.1*(x.τ-τ)+r.2*(x.s-s)+penalty t r.1 r.2 x.P x.T) := by
  unfold eval upper normSq penalty
  dsimp
  ring

theorem axis_eval : eval (axis false) u r = r.1 ∧ eval (axis true) u r = r.2 := by
  simp [axis,eval]

theorem row_sign (i : Side ι) :
    t * |(rows t τ s A i).d| = (rows t τ s A i).k := by
  rcases i with ⟨i,_|_⟩ | (_|_) <;> simp [rows,lower,upper,axis]

theorem expansion (z : Row) (u v : ℝ) (r s : Quote) :
    eval z v s = eval z u r + z.d*(v-u) + gx z r*(s.1-r.1) + gy z r*(s.2-r.2) -
      z.k/2*normSq (s-r) := by
  simp only [eval,gx,gy,normSq,Prod.fst_sub,Prod.snd_sub]
  ring

theorem slack_rows (h : Reads A f) (i : ι) :
    slack t (pair τ s) u f (site (A i)) r =
      min (eval (lower t τ s (A i)) u r) (eval (upper t τ s (A i)) u r) := by
  rw [slack,lower_eval,upper_eval,(reads_pressure h i).1,(reads_pressure h i).2,(h i).1]
  rfl

theorem priced_iff (h : Reads A f) :
    Relaxed t (pair τ s) f (range (site ∘ A)) u r ↔
      ∀ i, 0 ≤ eval (rows t τ s A i) u r := by
  constructor
  · rintro ⟨ha,hb,hx⟩ (⟨i,_|_⟩ | (_|_))
    · exact (le_min_iff.mp ((slack_rows h i) ▸ hx _ ⟨i,rfl⟩)).1
    · exact (le_min_iff.mp ((slack_rows h i) ▸ hx _ ⟨i,rfl⟩)).2
    · exact (axis_eval (u := u) (r := r)).1.symm ▸ ha
    · exact (axis_eval (u := u) (r := r)).2.symm ▸ hb
  intro he
  refine ⟨(axis_eval (u := u) (r := r)).1 ▸ he (.inr false),
    (axis_eval (u := u) (r := r)).2 ▸ he (.inr true),?_⟩
  rintro _ ⟨i,rfl⟩
  rw [Function.comp_apply,slack_rows h i]
  exact le_min (he (.inl (i,false))) (he (.inl (i,true)))

theorem positive_iff (ht : 0 < t) (hc : IsCompact (range (site ∘ A)))
    (hf : BoundedLaw t f) (h : Reads A f) (hn : pair τ s ∉ range (site ∘ A)) :
    u ∈ Window t (pair τ s) f (range (site ∘ A)) ↔
      ∃ r, ∀ i, 0 < eval (rows t τ s A i) u r := by
  rw [window_ack ht hc hf hn]
  constructor
  · rintro ⟨r,ha,hb,hx⟩
    refine ⟨r,?_⟩
    rintro (⟨i,_|_⟩ | (_|_))
    · exact (lt_min_iff.mp ((slack_rows h i) ▸ hx _ ⟨i,rfl⟩)).1
    · exact (lt_min_iff.mp ((slack_rows h i) ▸ hx _ ⟨i,rfl⟩)).2
    · exact (axis_eval (u := u) (r := r)).1.symm ▸ ha
    · exact (axis_eval (u := u) (r := r)).2.symm ▸ hb
  rintro ⟨r,he⟩
  refine ⟨r,(axis_eval (u := u) (r := r)).1 ▸ he (.inr false),
    (axis_eval (u := u) (r := r)).2 ▸ he (.inr true),?_⟩
  rintro _ ⟨i,rfl⟩
  rw [Function.comp_apply,slack_rows h i]
  exact lt_min (he (.inl (i,false))) (he (.inl (i,true)))

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.lower_eval
#print axioms Kasumi.Impact.Envelope.Quadratic.upper_eval
#print axioms Kasumi.Impact.Envelope.Quadratic.axis_eval
#print axioms Kasumi.Impact.Envelope.Quadratic.row_sign
#print axioms Kasumi.Impact.Envelope.Quadratic.expansion
#print axioms Kasumi.Impact.Envelope.Quadratic.slack_rows
#print axioms Kasumi.Impact.Envelope.Quadratic.priced_iff
#print axioms Kasumi.Impact.Envelope.Quadratic.positive_iff
