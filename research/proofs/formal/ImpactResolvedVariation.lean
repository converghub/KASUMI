import ImpactResolvedControl

/-! Self-calibration across a material. On every active fluid crossing the
secant is affine in the sum of physical pressures. If that sum is not
essentially constant, two different secants recover the exponent and
offset, without any temperature equation or known fluid parameter.
The qualification by visible edge measure rules out using isolated points
where the jump law was never required. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled Flow Set
open StiffPhase (EOS)
open Interface (Caloric)

variable {I : Type} {p : Mesh I} {U : Set X} {i : I} {e f : Face I}
  {g k : I → EOS} {v : I → Caloric} {J K : Loads I}

def materials (g : I → EOS) (v : I → Caloric) (i : I) := known (g i) (v i)

def Active (i : I) (e : Face I) :=
  let l := e.l.phase i
  let r := e.r.phase i
  l.solid = false ∧ carrier e.g (point e) l ≠ 0 ∧ l.ρ (point e) ≠ r.ρ (point e)

def pressureSum (i : I) (e : Face I) :=
  (e.l.phase i).p (point e) + (e.r.phase i).p (point e)

def measuredSecant (i : I) (e : Face I) := secant (e.l.phase i) (e.r.phase i) (point e)

def twoPointExponent (i : I) (e f : Face I) :=
  (measuredSecant i e - measuredSecant i f) / (pressureSum i e - pressureSum i f)

def Varied (p : Mesh I) (U : Set X) (i : I) : Prop :=
  ∀ c : ℝ, ¬ OnEdges (fun e => Active i e → pressureSum i e = c) p U

def SufficientJumps (p : Mesh I) (U : Set X) : Prop :=
  ∀ i, OnEdges (fun e => ¬ Active i e) p U ∨ Varied p U i

theorem active_values (he : Active i e) (h : Labelled (materials g v) J e) :
    measuredSecant i e = (g i).γ * (pressureSum i e + 2 * (g i).pInf) ∧
    readOffset (.exponent (g i).γ) (e.l.phase i) (e.r.phase i) (point e) = (g i).pInf ∧
    readReference (.exponent (g i).γ) (e.l.phase i) (e.r.phase i) (point e) = (g i).q := by
  obtain ⟨hs,hm,hd⟩ := he
  have hc := crossing_kind (h i) hm (fun t => hd t.1)
  rw [hs,if_neg (by decide)] at hc
  obtain ⟨n,D,A,G,a,b,_,hl,hr,ht,hp,hc⟩ := hc
  change g i = G at hc
  subst G
  have hfit : Calibrated (.exponent (g i).γ) (g i) (e.l.phase i) (e.r.phase i) (point e) := rfl
  refine ⟨?_,offset_exact hl hr ht hp hfit,reference_exact hl hr ht hp hfit⟩
  rw [measuredSecant,secant_exact hl hr ht hp,pressureSum,←gas_pressure hl,←gas_pressure hr]
  ring

theorem two_points (he : Active i e) (hf : Active i f) (hd : pressureSum i e ≠ pressureSum i f)
    (h : Labelled (materials g v) J e) (k : Labelled (materials g v) J f) :
    twoPointExponent i e f = (g i).γ := by
  rw [twoPointExponent,div_eq_iff (sub_ne_zero.mpr hd),(active_values he h).1,
    (active_values hf k).1]
  ring

def Occurs {α : Type} : Patch α → Set X → Edge α → Prop
  | .leaf _, _, _ => False
  | .split G l r, A, e =>
    Occurs l (A ∩ side G (-1)) e ∨ Occurs r (A ∩ side G 1) e ∨
      ∃ y, face G y ∈ A ∧ e = meet G l r y

theorem occurs_on_edges {α : Type} (p : Patch α) (U : Set X) : OnEdges (Occurs p U) p U := by
  induction p generalizing U with
  | leaf => trivial
  | split G l r hl hr =>
    rw [OnEdges]
    exact ⟨edges_mono (hl _) (fun _ h => Or.inl h),
      edges_mono (hr _) (fun _ h => Or.inr (Or.inl h)),
      Filter.Eventually.of_forall fun y hy => Or.inr (Or.inr ⟨y,hy,rfl⟩)⟩

theorem two_events {P : Face I → Prop} (hv : Varied p U i) (h : OnEdges P p U) :
    ∃ e f, Active i e ∧ Active i f ∧ pressureSum i e ≠ pressureSum i f ∧
      Occurs p U e ∧ Occurs p U f ∧ P e ∧ P f := by
  have hh := edges_and (occurs_on_edges p U) h
  obtain ⟨e,he,ho,ha⟩ : ∃ e, Active i e ∧ Occurs p U e ∧ P e := by
    by_contra hn
    exact hv 0 (edges_mono hh fun e hp ht => (hn ⟨e,ht,hp⟩).elim)
  by_contra hn
  apply hv (pressureSum i e)
  exact edges_mono hh fun f hb hf => by
    by_contra hd
    exact hn ⟨e,f,he,hf,Ne.symm hd,ho,hb.1,ha,hb.2⟩

theorem gas_identified (hv : Varied p U i)
    (h : OnEdges (Labelled (materials g v) J) p U)
    (k' : OnEdges (Labelled (materials k v) K) p U) :
    (g i).γ = (k i).γ ∧ (g i).pInf = (k i).pInf ∧ (g i).q = (k i).q := by
  obtain ⟨e,f,he,hf,hd,_,_,⟨ha,hb⟩,⟨ha',hb'⟩⟩ := two_events hv (edges_and h k')
  have ht := (two_points he hf hd ha ha').symm.trans (two_points he hf hd hb hb')
  obtain ⟨hp,hq⟩ := (active_values he ha).2
  rw [ht] at hp hq
  exact ⟨ht,hp.symm.trans (active_values he hb).2.1,hq.symm.trans (active_values he hb).2.2⟩

theorem inactive_recovery {M N : I → Model} (hsame : (M i).solid = (N i).solid)
    (he : ¬ Active i e) : decode M e i = decode N e i := by
  have ht : traceShock (M i) e.g (point e) (e.l.phase i) (e.r.phase i) =
      traceShock (N i) e.g (point e) (e.l.phase i) (e.r.phase i) := by
    cases hs : (e.l.phase i).solid with
    | true => simp [traceShock,hs,hsame]
    | false =>
      by_cases hm : carrier e.g (point e) (e.l.phase i) = 0
      · rw [no_flux _ _ hm,no_flux _ _ hm]
      have hd : (e.l.phase i).ρ (point e) = (e.r.phase i).ρ (point e) :=
        by_contra fun hn => he ⟨hs,hm,hn⟩
      simp [traceShock,hs,gasShock,hd]
  simp only [decode,recover,ht]

theorem offset_recovery {M N : I → Model} (hsame : (M i).solid = (N i).solid)
    (hp : readOffset (M i).gas (e.l.phase i) (e.r.phase i) (point e) =
      readOffset (N i).gas (e.l.phase i) (e.r.phase i) (point e)) :
    decode M e i = decode N e i := by
  simp only [decode,recover,traceShock,gasShock,readExponent,hsame,hp]

variable [Fintype I]

theorem self_calibrated (hv : SufficientJumps p U)
    (h : OnEdges (Labelled (materials g v) J) p U)
    (k' : OnEdges (Labelled (materials k v) K) p U) :
    OnEdges (fun e => J e = K e) p U := by
  let P (i : I) (e : Face I) := decode (materials g v) e i = decode (materials k v) e i
  have he (i : I) : OnEdges (P i) p U := by
    rcases hv i with hn|hm
    · exact edges_mono hn fun _ hr => inactive_recovery (M := materials g v) (N := materials k v) rfl hr
    have hp := (gas_identified hm h k').2.1
    exact edges_mono h fun _ _ => offset_recovery (M := materials g v) (N := materials k v) (i:=i) rfl hp
  refine edges_mono (edges_and (edges_all (P := P) he) (edges_and (edges_exact h)
    (edges_exact k'))) ?_
  intro e hh
  rw [←hh.2.1,←hh.2.2]
  exact funext hh.1

theorem self_calibrated_heats (hv : SufficientJumps p U)
    (h : OnEdges (Labelled (materials g v) J) p U)
    (k' : OnEdges (Labelled (materials k v) K) p U)
    {φ : Scalar} (hs : Function.support φ ⊆ U) :
    heats p J φ = heats p K φ ∧ work p J φ = work p K φ :=
  readings_agree (self_calibrated hv h k') hs

open Control

theorem self_calibrated_ledger (hv : SufficientJumps p U)
    (h : OnEdges (Labelled (materials g v) J) p U)
    (k' : OnEdges (Labelled (materials k v) K) p U)
    {ws : List Wall} {a b : ℝ} (hs : cell (slab a b ws) ⊆ U) :
    ledger p J ws a b = ledger p K ws a b := by
  obtain ⟨he,hw⟩ := self_calibrated_heats hv h k' (unit_support.trans hs)
  simp only [ledger,he,hw]

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.active_values
#print axioms Kasumi.Impact.Atlas.Resolved.two_points
#print axioms Kasumi.Impact.Atlas.Resolved.occurs_on_edges
#print axioms Kasumi.Impact.Atlas.Resolved.two_events
#print axioms Kasumi.Impact.Atlas.Resolved.gas_identified
#print axioms Kasumi.Impact.Atlas.Resolved.inactive_recovery
#print axioms Kasumi.Impact.Atlas.Resolved.offset_recovery
#print axioms Kasumi.Impact.Atlas.Resolved.self_calibrated
#print axioms Kasumi.Impact.Atlas.Resolved.self_calibrated_heats
#print axioms Kasumi.Impact.Atlas.Resolved.self_calibrated_ledger
