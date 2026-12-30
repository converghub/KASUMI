import ImpactQuadraticFlat
import ImpactEnvelopeObserved

/-! Optional strict lower readings at the hidden state only. The observed chart stays unchanged. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


def threshold (p q : ℝ) (i : Bool) : Row :=
  if i then ⟨-q,0,0,1,0⟩ else ⟨-p,0,1,0,0⟩

def sensor (t τ σ p q : ℝ) (A : ι → Reading) : Side ι → Row :=
  Sum.elim (fun z => if z.2 then upper t τ σ (A z.1) else lower t τ σ (A z.1)) (threshold p q)

def screened (t : ℝ) (x : Plane) (p q : ℝ) (f : Plane → ℝ) :=
  BoundedLaw t f ∧ p < pval f x ∧ q < tval f x

variable {p q : ℝ}

theorem sensor_curvature (t τ σ p q : ℝ) (A : ι → Reading) :
    Curvature t (sensor t τ σ p q A) := by
  rintro (⟨i,b⟩|z)
  · exact observations t τ σ A (.inl (i,b))
  cases z <;> simp [sensor,threshold]

theorem sensor_zero : sensor t τ σ 0 0 A = rows t τ σ A := by
  funext i
  rcases i with ⟨i,_|_⟩|(_|_) <;> simp [sensor,rows,threshold,axis]

theorem threshold_rows :
    eval (threshold p q false) u r = r.1-p ∧ eval (threshold p q true) u r = r.2-q := by
  simp [eval,threshold,sub_eq_add_neg,add_comm]

theorem sensor_rows (h : Reads A f) :
    (∀ i, 0 < eval (sensor t τ σ p q A i) u r) ↔
      p < r.1 ∧ q < r.2 ∧ ∀ i, 0 < slack t (pair τ σ) u f (site (A i)) r := by
  constructor
  · intro he
    have h1 := he (.inr false)
    have h2 := he (.inr true)
    change 0 < eval (threshold p q false) u r at h1
    change 0 < eval (threshold p q true) u r at h2
    rw [threshold_rows.1,sub_pos] at h1
    rw [threshold_rows.2,sub_pos] at h2
    refine ⟨h1,h2,fun i => ?_⟩
    rw [slack_rows h i]
    exact lt_min (he (.inl (i,false))) (he (.inl (i,true)))
  rintro ⟨h1,h2,hs⟩ (⟨i,_|_⟩|(_|_))
  · exact (lt_min_iff.mp ((slack_rows h i) ▸ hs i)).1
  · exact (lt_min_iff.mp ((slack_rows h i) ▸ hs i)).2
  · exact (threshold_rows (u := u) (r := r) (p := p) (q := q)).1.symm ▸ sub_pos.mpr h1
  · exact (threshold_rows (u := u) (r := r) (p := p) (q := q)).2.symm ▸ sub_pos.mpr h2

theorem sensor_enter (ht : 0 < t) (hn : pair τ σ ∉ range (site ∘ A))
    (hf : screened t (pair τ σ) p q f) (hr : Reads A f) :
    Strict (sensor t τ σ p q A) (f (pair τ σ)) := by
  refine ⟨(pval f (pair τ σ),tval f (pair τ σ)),(sensor_rows hr).mpr ⟨hf.2.1,hf.2.2,?_⟩⟩
  intro i
  exact (slack_pos _ _).mpr (allows_of_fit ht hf.1 (fun _ _ => EventuallyEq.rfl) hn _ ⟨i,rfl⟩)

theorem sensor_reach [Finite ι] (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : BoundedLaw t f) (hr : Reads A f) (hu : Strict (sensor t τ σ p q A) u) :
    ∃ G, screened t (pair τ σ) p q G ∧ Fits f G (range (site ∘ A)) ∧ G (pair τ σ) = u := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨ha,hb,h⟩ := (sensor_rows hr).mp hs
  have hc := (finite_range (site ∘ A)).isCompact
  obtain ⟨G,hG,hfit,he,hg⟩ :=
    insert_capped cone_open cone_convex ht hc hf (u := u) (p := pair τ σ)
      ((slope_mem s.1 s.2).mpr ⟨hp.trans_lt ha,hq.trans_lt hb⟩)
      (by rintro _ ⟨i,rfl⟩; exact (allows_iff _).mp ((slack_pos _ _).mp (h i)))
  refine ⟨G,⟨hG,?_⟩,hfit,he⟩
  simpa [pval,tval,hg,slope_apply,fst,snd] using And.intro ha hb

theorem sensor_iff [Finite ι] [Nonempty ι] (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A)) :
    (∃ F, screened t (pair τ σ) p q F ∧ Reads A F ∧ F (pair τ σ) = u) ↔
    Strict (sensor t τ σ p q A) u := by
  constructor
  · rintro ⟨F,hF,hr,rfl⟩
    exact sensor_enter ht hn hF hr
  intro hu
  obtain ⟨F,hF,hr⟩ := tight_table ht ha
  obtain ⟨G,hG,hg,he⟩ := sensor_reach ht hp hq hF hr hu
  exact ⟨G,hG,reads_fits hr hg,he⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_curvature
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_zero
#print axioms Kasumi.Impact.Envelope.Quadratic.threshold_rows
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_rows
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_enter
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_reach
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_iff
