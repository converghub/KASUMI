import OpticDomain

/-! Apply the same scalar certificate to a normalized pressure sensor with its calibrated full-scale range. The installed input is checked independently. -/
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

def channel (N i : ℕ) (s w e : ℚ) : Channel ℚ :=
  ⟨i,s,tolerance N i s w e⟩
def install (i : ℕ) (s e : ℚ) : Input 1 :=
  ⟨I.n,I.lo,I.hi,I.time,fun _ => channel (I.n+2) i s (I.hi-I.lo) e⟩
def anyBank (a : Range) (N : ℕ) (e t r : ℝ) :=
  ∃ (m : ℕ) (K : Fin (m+1) → ℕ) (S : Fin (m+1) → ℝ),
    (∀ i, 0≤S i) ∧ Transfer.radius a N (network N a K S e) t≤r

variable {σ η : ℚ}

theorem installed (hi : I.ok=true) (i : ℕ) (s e : ℚ) :
    liftAll (install I i s e).prob=network (I.n+2) (domain I hi)
      (fun _ : Fin 1 => i) (fun _ => s) e := by
  funext j
  simp [install,liftAll,liftChannel,channel,network,domain,tolerance,spanPow]

theorem positive_input (hi : I.ok=true) (i : ℕ) (hs : 0≤σ) (he : 0≤η) :
    (install I i σ η).ok=true := by
  obtain ⟨hl,hh,ht,hw,_⟩ := of_decide_eq_true hi
  rw [Input.ok,decide_eq_true_eq]
  refine ⟨hl,hh,ht,hw,fun _ => ⟨hs,?_⟩⟩
  change 0≤tolerance (I.n+2) i σ (I.hi-I.lo) η
  have hu := sub_nonneg.mpr hh.le
  exact mul_nonneg (by positivity) (sub_nonneg.mpr
    (pow_le_pow_left₀ hs (le_add_of_nonneg_right hu) _))

theorem solo (hi : I.ok=true) (i : ℕ) (s e : ℚ) (hs : 0≤s) (he : 0≤e) :
    Transfer.radius (domain I hi) (I.n+2) (liftAll (install I i s e).prob) I.time =
      oneRadius (domain I hi) (I.n+2) i s e I.time := by
  rw [installed I hi]
  obtain ⟨_,ha⟩ := joint_best (by omega : 2≤I.n+2) (domain I hi) (fun _ : Fin 1 => i)
    (S:=fun _ => s) (fun _ => Rat.cast_nonneg.mpr hs) (e:=e) (by exact_mod_cast he)
  exact ha I.time

theorem certified {z : ℚ} {o : Ordering} (hi : I.ok=true)
    (i : ℕ) (hs : 0≤σ) (he : 0≤η) (hz : auditFast (install I i σ η) R₀ z=some o) :
    Ray.Rel o (oneRadius (domain I hi) (I.n+2) i σ η I.time) R₀ := by
  rw [audit_eq] at hz
  have h₁ := accepts _ hz
  rw [h₁,←solo I hi i σ η hs he]
  obtain ⟨hb,hd,_,ht⟩ := data I hi
  have h := network_ok (I.n+2) (domain I hi) (fun _ : Fin 1 => i) (S:=fun _ => σ)
    (fun _ => Rat.cast_nonneg.mpr hs) (e:=η) (by exact_mod_cast he)
  rw [←installed] at h
  exact Transfer.exact (by omega) hb hd h (by exact_mod_cast ht.1) _

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.installed
#print axioms Kasumi.Buried.Moment.Higher.Optic.positive_input
#print axioms Kasumi.Buried.Moment.Higher.Optic.solo
#print axioms Kasumi.Buried.Moment.Higher.Optic.certified
