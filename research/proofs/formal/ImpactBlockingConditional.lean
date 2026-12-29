import ImpactBlockingCharts

/-! Exact conditional spectrum at a fixed pressure and temperature. Whenever a
width is strict, two smooth charts realize a larger energy separation while
agreeing on open neighborhoods of every measured point. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

def observe (F : Plane → ℝ) (x : Plane) : Quote := (pval F x,tval F x)

variable {F : Plane → ℝ} {d : ℝ}

theorem observed_rows (ht : 0 < t) (hn : pair τ σ ∉ range (site ∘ A))
    (hf : screened t (pair τ σ) p q F) (hr : Reads A F) :
    ∀ i, 0 < eval (sensor t τ σ p q A i) (F (pair τ σ)) (observe F (pair τ σ)) := by
  apply (sensor_rows hr).mpr
  refine ⟨hf.2.1,hf.2.2,fun i => ?_⟩
  exact (slack_pos _ _).mpr (allows_of_fit ht hf.1 (fun _ _ => Filter.EventuallyEq.rfl)
    hn _ ⟨i,rfl⟩)

variable [Finite ι]

theorem prescribe (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : BoundedLaw t F) (hr : Reads A F)
    (h : ∀ i, 0 < eval (sensor t τ σ p q A i) u r) :
    ∃ G, screened t (pair τ σ) p q G ∧ Fits F G (range (site ∘ A)) ∧
      G (pair τ σ) = u ∧ observe G (pair τ σ) = r := by
  obtain ⟨ha,hb,hs⟩ := (sensor_rows hr).mp h
  obtain ⟨G,hG,hfit,he,hg⟩ := insert_capped cone_open cone_convex ht
    (finite_range (site ∘ A)).isCompact hf (u := u) (p := pair τ σ)
    ((slope_mem r.1 r.2).mpr ⟨hp.trans_lt ha,hq.trans_lt hb⟩)
    (by rintro _ ⟨i,rfl⟩; exact (allows_iff _).mp ((slack_pos _ _).mp (hs i)))
  refine ⟨G,⟨hG,?_⟩,hfit,he,?_⟩
  · simpa [pval,tval,hg,slope_apply,fst,snd] using And.intro ha hb
  simp [observe,pval,tval,hg,slope_apply,fst,snd]

theorem conditional {i j : ι} (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : BoundedLaw t F) (hr : Reads A F) (hn : pair τ σ ∉ range (site ∘ A))
    (hm : Minima t τ σ A r i j) :
    (∃ G, screened t (pair τ σ) p q G ∧ Fits F G (range (site ∘ A)) ∧
      G (pair τ σ) = u ∧ observe G (pair τ σ) = r) ↔
    p < r.1 ∧ q < r.2 ∧ u ∈ Ioo (-low t τ σ A r i) (high t τ σ A r j) := by
  rw [← open_sensor hm]
  refine ⟨?_,prescribe ht hp hq hf hr⟩
  rintro ⟨G,hG,he,rfl,hx⟩
  rw [← hx]
  exact observed_rows ht hn hG (reads_fits hr he)

variable [Nonempty ι]

theorem split_width (h : Strict (width t τ σ p q A) d) (hd : 0 ≤ d) :
    ∃ u v r, d < v-u ∧ (∀ i, 0 < eval (sensor t τ σ p q A i) u r) ∧
      (∀ i, 0 < eval (sensor t τ σ p q A i) v r) := by
  obtain ⟨r,he⟩ := h
  obtain ⟨i,j,hm⟩ := minima t τ σ A r
  obtain ⟨hx,hy,hz⟩ := (open_width hm).mp he
  let ε := (low t τ σ A r i + high t τ σ A r j - d)/4
  refine ⟨-low t τ σ A r i + ε, high t τ σ A r j - ε,r,?_,
    (open_sensor hm).mpr ⟨hx,hy,?_,?_⟩,(open_sensor hm).mpr ⟨hx,hy,?_,?_⟩⟩ <;>
    unfold ε <;> linarith

theorem indistinguishable (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : BoundedLaw t F) (hr : Reads A F)
    (h : Strict (width t τ σ p q A) d) (hd : 0 ≤ d) :
    ∃ G H, screened t (pair τ σ) p q G ∧ screened t (pair τ σ) p q H ∧
      Fits F G (range (site ∘ A)) ∧ Fits F H (range (site ∘ A)) ∧
      observe G (pair τ σ) = observe H (pair τ σ) ∧ d < H (pair τ σ) - G (pair τ σ) := by
  obtain ⟨u,v,r,he,hu,hv⟩ := split_width h hd
  obtain ⟨G,hG,hg,h1,h2⟩ := prescribe ht hp hq hf hr hu
  obtain ⟨H,hH,hh,h3,h4⟩ := prescribe ht hp hq hf hr hv
  exact ⟨G,H,hG,hH,hg,hh,h2.trans h4.symm,by rwa [h3,h1]⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.observed_rows
#print axioms Kasumi.Impact.Envelope.Blocking.prescribe
#print axioms Kasumi.Impact.Envelope.Blocking.conditional
#print axioms Kasumi.Impact.Envelope.Blocking.split_width
#print axioms Kasumi.Impact.Envelope.Blocking.indistinguishable
