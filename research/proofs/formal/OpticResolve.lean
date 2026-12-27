import OpticReadout

/-! Decide feasibility against every finite admissible sensor bank and return a witness for the chosen degree. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}

def picked (hv : valid I R₀=true) := degree (I.n+2) I.B I.D I.time R₀ (reachable I R₀ hv)

def ask (i : ℕ) (s e : ℚ) : Option (ℕ × ℚ × Ordering) := do
  let J := install I i s e
  let (prec,z) ← swift J R₀
  let c ← auditFast J R₀ z
  return (prec,z,c)

def optimum (e : ℚ) : Option (ℕ × ℕ × ℚ × Ordering) := do
  let i ← select I R₀
  let d ← ask I R₀ i 0 e
  return (i,d)

theorem ready_ask (hi : I.ok=true) (i : ℕ) (hs : 0≤σ) (he : 0≤η) :
    ∃ p z c, ask I R₀ i σ η=some (p,z,c) := by
  obtain ⟨p,hp,hc⟩ := succeeds _ R₀ (positive_input I hi i hs he)
  refine ⟨p.1,p.2,?_⟩
  simp [ask,hp,hc]

theorem ask_rel (hi : I.ok=true) (i : ℕ) (hs : 0≤σ) (he : 0≤η) {p : ℕ} {z : ℚ}
    (hz : ask I R₀ i σ η=some (p,z,o)) :
    Ray.Rel o (oneRadius (domain I hi) (I.n+2) i σ η I.time) R₀ := by
  obtain ⟨⟨u,v⟩,hp,hc⟩ := succeeds _ R₀ (positive_input I hi i hs he)
  simp [ask,hp,hc] at hz
  rw [←hz.2.2]
  exact certified I R₀ hi i hs he hc

theorem can_any (hv : valid I R₀=true) (he : 0≤η) {p : ℕ} {z : ℚ}
    (hz : ask I R₀ (picked I R₀ hv) 0 η=some (p,z,o)) :
    o≠.gt ↔ anyBank (domain I (of_decide_eq_true hv).1) (I.n+2) η I.time R₀ := by
  obtain ⟨v,h⟩ := applies I R₀ hv
  have he' : 0≤(η:ℝ) := by exact_mod_cast he
  have hc := choice h (reachable I R₀ hv)
  have hf := pure_power h.order hc.start he' h.time ⟨h.left.le,h.right.le⟩ h.right
  rw [←h.target,←(Rat.cast_zero : ((0:ℚ):ℝ)=0)] at hf
  rw [Transfer.rel_le (ask_rel I R₀ _ _ le_rfl he hz),picked,hf,anyBank,exact_frontier h he' (reachable I R₀ hv)]

theorem result (hv : valid I R₀=true) (he : 0≤η) :
    ∃ k p z c, optimum I R₀ η=some (k,p,z,c) ∧
      Ray.Rel c (oneRadius (domain I (of_decide_eq_true hv).1) (I.n+2) k 0 η I.time) R₀ ∧
      (c≠.gt ↔ anyBank (domain I (of_decide_eq_true hv).1) (I.n+2) η I.time R₀) := by
  have hi := (of_decide_eq_true hv).1
  obtain ⟨p,z,c,hc⟩ := ready_ask I R₀ hi (picked I R₀ hv) le_rfl he
  have hh := ask_rel I R₀ hi _ le_rfl he hc
  rw [Rat.cast_zero] at hh
  refine ⟨_,p,z,c,?_,hh,can_any I R₀ hv he hc⟩
  have ht : select I R₀=some (picked I R₀ hv) := by rw [select,dif_pos hv];rfl
  simp [optimum,ht,hc]

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.ready_ask
#print axioms Kasumi.Buried.Moment.Higher.Optic.ask_rel
#print axioms Kasumi.Buried.Moment.Higher.Optic.can_any
#print axioms Kasumi.Buried.Moment.Higher.Optic.result
