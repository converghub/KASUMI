import HeatBox
import FVTube

/-! The public output consists of five intervals plus a joint interval.
Only computed data enter the estimator. The exact solutions appear under
universal quantification in its soundness theorem. -/
noncomputable section
namespace Kasumi.FiveBounds
open HeatBox FaceHeat CompareFV FiveTerms Slab

structure Box where
  shock : Band
  friction : Band
  space : Band
  time : Band
  iteration : Band

def Contains (c : Box) (p : Split) :=
  In c.shock p.shock ∧ In c.friction p.friction ∧
  In c.space p.space ∧ In c.time p.time ∧ In c.iteration p.iteration

def point (x : ℝ) : Band := ⟨x,x⟩

theorem at_point (x : ℝ) : In (point x) x := ⟨le_rfl,le_rfl⟩

theorem limits {u : Box} {p : Split} (h : Contains u p) :
    |p.shock| ≤ mag u.shock ∧ |p.friction| ≤ mag u.friction ∧
    |p.space| ≤ mag u.space ∧ |p.time| ≤ mag u.time ∧ |p.iteration| ≤ mag u.iteration :=
  ⟨absolute h.1,absolute h.2.1,absolute h.2.2.1,absolute h.2.2.2.1,absolute h.2.2.2.2⟩

def combine (shock friction change semi step : Band) (observed : ℝ) : Box :=
  ⟨shock,friction,gap semi change,gap step semi,gap (point observed) step⟩

def joint (shock friction change : Band) (observed : ℝ) : Band :=
  ⟨observed-change.hi+shock.lo+friction.lo,observed-change.lo+shock.hi+friction.hi⟩

variable {C F I A : Type*} [Fintype C] [Fintype F] [Fintype I] [Fintype A]
    {g : I → StiffPhase.EOS} {S : Scheme C F I A} {q : ℝ → State C I A} {t : ℕ → ℝ}
    {v z : ℕ → State C I A} {N : ℕ} {a b : ℝ}

def semiBand (t : ℕ → ℝ) (d : FVTube.Data C I A) (z : ℕ → State C I A) (N : ℕ) :=
  span (internal (d.semi N)-internal (z 0)) (FVTube.semiError t N d)

def stepBand (S : Scheme C F I A) (t : ℕ → ℝ) (d : FVTube.Data C I A)
    (z : ℕ → State C I A) (N : ℕ) :=
  span (internal (d.be N)-internal (z 0)) (FVTube.beError S t N d)

def estimate (shock friction change : Band)
    (S : Scheme C F I A) (t : ℕ → ℝ) (d : FVTube.Data C I A) (z : ℕ → State C I A) (N : ℕ) :=
  combine shock friction change (semiBand t d z N) (stepBand S t d z N) (increment z N)

theorem verified {B : Book} {shock friction change : Band} (hb : B.closes)
    (hs : In shock B.shock) (hf : In friction B.drag) (hu : In change B.change)
    (hab : a ≤ b) (tr : Trial g S q t v z N a b) {d : FVTube.Data C I A}
    (h : FVTube.Valid S t N (z 0) d)
    (hq : ∀ s ∈ Set.Icc a b, d.domain (q s)) (hv : ∀ i, i ≤ N → d.domain (v i)) :
    let p := parts S q t v z N a b B
    Contains (estimate shock friction change S t d z N) p ∧
    In (gap (point (increment z N)) change) (p.space+p.time+p.iteration) ∧
    In (joint shock friction change (increment z N)) p.sum ∧
    B.net (increment z N) = p.sum := by
  intro p
  obtain ⟨h1,h2⟩ := FVTube.bounds tr h hq hv
  obtain ⟨hc,_,_,hx,hy,hz,_⟩ := FiveTerms.compare hb hab tr
  let X := internal (q b)-internal (z 0)
  let Y := internal (v N)-internal (z 0)
  have hX : In (semiBand t d z N) X := by
    apply of_abs
    simpa [X] using h1
  have hY : In (stepBand S t d z N) Y := by
    apply of_abs
    simpa [Y] using h2
  have e1 : p.space = X - B.change := by unfold X; rw [tr.initial.2]; exact hx
  have e2 : p.time = Y-X := by simp only [X,Y,sub_sub_sub_cancel_right]; exact hy
  have e3 : p.iteration = increment z N-Y := by
    simp only [increment,Y,sub_sub_sub_cancel_right]; exact hz
  have ht : p.space+p.time+p.iteration = increment z N-B.change := by rw [e1,e2,e3]; ring
  refine ⟨⟨hs,hf,?_,?_,?_⟩,?_,?_,hc⟩
  · rw [e1]; exact HeatBox.sub hX hu
  · rw [e2]; exact HeatBox.sub hY hX
  · rw [e3]; exact HeatBox.sub (at_point _) hY
  · rw [ht]; exact HeatBox.sub (at_point _) hu
  have he : p.sum = increment z N-B.change+B.shock+B.drag := by
    change B.net (increment z N) = p.sum at hc
    rw [←hc,Book.net]
    have hk := hb.1
    unfold Book.net at hk
    linarith only [hk]
  rw [he]
  exact ⟨add_le_add (add_le_add (sub_le_sub le_rfl hu.2) hs.1) hf.1,
    add_le_add (add_le_add (sub_le_sub le_rfl hu.1) hs.2) hf.2⟩
end Kasumi.FiveBounds
#print axioms Kasumi.FiveBounds.at_point
#print axioms Kasumi.FiveBounds.limits
#print axioms Kasumi.FiveBounds.verified
