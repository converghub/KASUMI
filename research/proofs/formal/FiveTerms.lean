import CompareFV

/-! A signed five-term energy comparison, per transverse slice.
The continuous part is obtained by integrating the mass, momentum and
energy equations on both sides. The other three terms use the same
spatial operator and boundary rule. No channel is defined by subtracting
the other four from the measured heat. -/
noncomputable section
namespace Kasumi.FiveTerms
open CompareFV FaceHeat Slab MovingPatch Finset
open StiffPhase (EOS)

structure Split where
  shock : ℝ
  friction : ℝ
  space : ℝ
  time : ℝ
  iteration : ℝ

def Split.sum (e : Split) :=
  e.shock + e.friction + e.space + e.time + e.iteration

def Split.prefixes (e : Split) :=
  (e.shock,e.shock+e.friction,e.shock+e.friction+e.space,
    e.shock+e.friction+e.space+e.time,e.sum)

theorem recover (x y : Split) : x.prefixes = y.prefixes ↔ x = y := by
  constructor
  · intro he
    cases x
    cases y
    simp only [Split.prefixes,Split.sum,Prod.mk.injEq] at he
    congr 1 <;> linarith only [he]
  exact fun he => by rw [he]

variable {C F I A B : Type*} [Fintype C] [Fintype F] [Fintype I] [Fintype A] [Fintype B]
  (S : Scheme C F I A) (q : ℝ → State C I A) (t : ℕ → ℝ)
  (v z : ℕ → State C I A) (N : ℕ) (a b : ℝ)

def resolvedHeat := quadrature S t v N + loss v N
def drift := (quadrature S t z N - quadrature S t v N) + (loss z N - loss v N)
def parts (d : Book) : Split :=
  ⟨d.shock,d.drag,semivalue S q a b-d.change,
    resolvedHeat S t v N-semivalue S q a b,drift S t v z N+defect S t z N⟩

variable {S q t v z N a b} {g : I → EOS} {d : Book}

theorem compare (hc : d.closes) (ht : a ≤ b) (h : Trial g S q t v z N a b) :
    let e := parts S q t v z N a b d
    d.net (increment z N) = e.sum ∧ 0 ≤ e.shock ∧ 0 ≤ e.friction ∧
    e.space = internal (q b) - internal (q a) - d.change ∧
    e.time = internal (v N) - internal (q b) ∧
    e.iteration = internal (z N) - internal (v N) ∧
    (e.iteration = defect S t z N ↔ drift S t v z N = 0) := by
  intro e
  have hs := continuous_time ht h.semi
  have hv : increment v N = resolvedHeat S t v N := integrated h.converged h.complete
  have hz := sum_path h.stopped
  have hd : drift S t v z N + defect S t z N = increment z N-increment v N := by
    rw [hz,hv,drift,resolvedHeat]
    ring
  refine ⟨?_,hc.2.1,hc.2.2,?_,?_,?_,?_⟩
  · have h0 := hc.1
    unfold Book.net at h0
    simp only [e,parts,Split.sum,hd,Book.net,←hv]
    linarith only [h0]
  · exact congrArg (fun x => x-d.change) hs
  · change resolvedHeat S t v N - semivalue S q a b = _
    rw [←hv,hs,increment,h.initial.1]
    ring
  · change drift S t v z N + defect S t z N = _
    rw [hd,increment,increment,h.initial.1,h.initial.2]
    ring
  · exact add_eq_right

theorem pde {f : Frame A B} {w y : Patch I A B} {l s r : ℝ}
    (hc : Across g f w y a b l s r) (h : Trial g S q t v z N a b) :
    let d := book g f w y a b l s r
    let e := parts S q t v z N a b d
    internal (z N) - internal (q a) + d.outflow - d.reversible =
      e.shock + e.friction + e.space + e.time + e.iteration ∧
    0 ≤ e.shock ∧ 0 ≤ e.friction ∧
    e.space = internal (q b)-internal (q a) - (d.finish-d.start) ∧
    e.time = internal (v N)-internal (q b) ∧
    e.iteration = internal (z N)-internal (v N) ∧
    (e.iteration = defect S t z N ↔ drift S t v z N = 0) := by
  intro d e
  have H := compare (balance hc) hc.left.time h
  refine ⟨?_,H.2⟩
  rw [←h.initial.2]
  exact H.1

/-- The full equality in terms of fields, integrated conservative fluxes
and the residuals of the stopped trajectory. -/
theorem expanded {f : Frame A B} {w y : Patch I A B} {l s r : ℝ}
    (hc : Across g f w y a b l s r) (h : Trial g S q t v z N a b) :
    let d := book g f w y a b l s r
    internal (z N)-internal (q a)+d.outflow-d.reversible =
      (∫ u in a..b, heating g f w y s u) +
      (quad a b l s (MovingPatch.drag w)+quad a b s r (MovingPatch.drag y)) +
      ((∫ u in a..b, OpenFV.source (q u) (S.faces u (q u)) (S.ports u (q u))) - d.change) +
      (quadrature S t v N + loss v N - semivalue S q a b) +
      ((quadrature S t z N - quadrature S t v N) + (loss z N - loss v N) + defect S t z N) :=
  (pde hc h).1

theorem measured (hc : d.closes) (ht : a ≤ b) (h : Trial g S q t v z N a b) :
    (parts S q t v z N a b d).prefixes =
      (d.shock,d.net d.change,d.net (internal (q b)-internal (q a)),
       d.net (increment v N),d.net (increment z N)) := by
  have hc' := hc.1
  have hs := continuous_time ht h.semi
  have hv := integrated h.converged h.complete
  have he := (compare hc ht h).1
  rw [Split.prefixes,←he]
  simp only [parts,resolvedHeat,hv,hs]
  unfold Book.net at hc' ⊢
  simp only [Prod.mk.injEq]
  refine ⟨trivial,?_⟩
  exact ⟨hc'.symm,by linarith only [hc'],by linarith only [hc'],trivial⟩
end Kasumi.FiveTerms
#print axioms Kasumi.FiveTerms.recover
#print axioms Kasumi.FiveTerms.compare
#print axioms Kasumi.FiveTerms.pde
#print axioms Kasumi.FiveTerms.expanded
#print axioms Kasumi.FiveTerms.measured
