import ImpactBlockingVisits

/-! Sampling with replacement on the original readings. Signed widths are
well-defined on every nonempty tuple, including repeats and infeasible tables.
The objective decreases under insertion and depends only on the set of sites. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Sample
open Quadratic Set
open Classical

structure Data (ι : Type*) where
  t : ℝ
  τ : ℝ
  σ : ℝ
  p : ℝ
  q : ℝ
  A : ι → Reading
  pos : 0 < t

variable {ι : Type*} {d : Data ι} {m : ℕ}

variable {κ η : Type*} {f : κ → ι} {g : η → ι} {u v : ℝ} {r s : Quote}
  {a : Weights (Cut κ)} {b : Weights (Cut η)}

def rows (d : Data ι) (f : κ → ι) := width d.t d.τ d.σ d.p d.q (d.A ∘ f)

def score (d : Data ι) (f : κ → ι) : ℝ :=
  sSup {u | ∃ r w, Stationary (rows d f) u r w}

def changes (d : Data ι) (f : Fin m → ι) (i : ι) :=
  score d (Fin.cons i f) < score d f

theorem pull (h : range f ⊆ range g) (he : Feasible (rows d g) u r) :
    Feasible (rows d f) u r := by
  choose e hh using fun i => h (mem_range_self (f := f) i)
  have he' := subfeasible e he
  have hf : g ∘ e = f := funext hh
  rwa [Function.comp_assoc,hf] at he'

variable [Finite κ] [Nonempty κ]

theorem value (h : Stationary (rows d f) u r a) : score d f = u := by
  have he : {v | ∃ s w, Stationary (rows d f) v s w} = {u} := by
    ext v
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨s,w,hv⟩
      exact le_antisymm (FourSite.dominates d.pos h hv.feasible)
        (FourSite.dominates d.pos hv h.feasible)
    rintro rfl
    exact ⟨r,a,h⟩
  rw [score,he,csSup_singleton]

theorem optimum (d : Data ι) (f : κ → ι) :
    ∃ r w, Stationary (rows d f) (score d f) r w := by
  obtain ⟨u,r,w,h⟩ := peak d.pos d.τ d.σ d.p d.q (d.A ∘ f)
  exact ⟨r,w,(value (d := d) h).symm ▸ h⟩

theorem compressed (d : Data ι) (f : κ → ι) :
    ∃ h : Fin 4 → κ, score d (f ∘ h) = score d f := by
  obtain ⟨r,w,h⟩ := optimum d f
  obtain ⟨g,v,hv⟩ := four_readings d.pos h
  exact ⟨g,value hv⟩

variable [Finite η] [Nonempty η]

theorem mono (d : Data ι) (h : range f ⊆ range g) : score d g ≤ score d f := by
  obtain ⟨r,w,hr⟩ := optimum d f
  obtain ⟨s,v,hs⟩ := optimum d g
  exact FourSite.dominates d.pos hr (pull h hs.feasible)

theorem congruent (d : Data ι) (h : range f = range g) : score d f = score d g :=
  le_antisymm (mono d h.ge) (mono d h.le)

theorem strict_iff (h : Stationary (rows d f) u r a) (hf : range f ⊆ range g) :
    score d g < score d f ↔ ¬ Feasible (rows d g) u r := by
  constructor
  · intro hl he
    obtain ⟨_,_,hs⟩ := optimum d g
    rw [value h] at hl
    exact not_le.mpr hl (FourSite.dominates d.pos hs he)
  intro hn
  refine (mono d hf).lt_of_ne ?_
  intro he
  obtain ⟨s,v,hs⟩ := optimum d g
  rw [he,value h] at hs
  obtain ⟨_,_,hb⟩ := baseline d.t d.τ d.σ d.p d.q (d.A ∘ f)
  have ht := d.pos
  have hr := same_quote (by positivity : 0 < 2*d.t) (curvature _ _ _ _ _ _)
    h (mass_neg h ht hb).ne (pull hf hs.feasible)
  exact hn (hr ▸ hs.feasible)

end Kasumi.Impact.Envelope.Blocking.Sample
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.pull
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.value
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.optimum
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.compressed
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.mono
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.congruent
#print axioms Kasumi.Impact.Envelope.Blocking.Sample.strict_iff
