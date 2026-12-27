import LobeBudget

/-! Reference-free six-output existence theorem. Pressure errors are fractions of the full pressure span, not errors in an aggregate channel. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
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
open Polynomial.Chebyshev
variable {p q : ℝ[X]}
variable {U V : List ℝ} {F G : ℝ → ℝ} {H A E : ℕ → ℝ}
variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {T₀ : Train a} {t₀ : ℝ} {J : List ℝ} {u : History a n}
open Kasumi.BuriedFV

def solves (a : Range) (n : ℕ) (J : List ℝ) (d r : ℝ) :=
  ∃ Z : History a n → List ℝ → Components, ∀ (T₀ : Train a) V, T₀.points.length=n+1 →
    measured d (units T₀) V → Within r (exactTerms D₀ α L hL g₀ y₀ T₀ J)
      (Z (history D₀ g₀ y₀ α L hL T₀ n) V)

theorem transfer (ha : a.lo<a.hi) (hn : 1≤n) (hk : 0<k) (hs : Schedule a J) (he : 0≤e)
    (Q : History a n → List ℝ → ℝ)
    (hQ : ∀ (T₀ : Train a) V, T₀.points.length=n+1 → measured d (units T₀) V →
      |powers (units T₀) k-Q (history D₀ g₀ y₀ α L hL T₀ n) V|≤(n+1:ℕ)*e)
    (hr : oneRadius a (n+1) k 0 e J.sum≤r) :
    solves D₀ g₀ y₀ α L hL a n J d r := by
  have hm : Noise (box (margin a (n+1) k e)) := box_noise fun _ =>
    tolerance_nn _ _ le_rfl (sub_nonneg.mpr ha.le) he
  have hf : ∀ i, Probe a (n+1) (sense a (n+1) k i) := fun _ =>
    sensor _ _ (sub_le_self _ le_rfl)
  have ht : ∀ i : Unit, 0≤(fun _ => (0:ℝ)) i := fun _ => le_rfl
  have he := (Higher.joint D₀ g₀ y₀ α L hL ha (by omega) hf hm ht hs (r:=r)).mpr hr
  obtain ⟨Z,hZ⟩ := he
  refine ⟨fun u V => Z u (single (output a (n+1) k (Q u V))),fun T₀ V hl hd =>
    hZ T₀ _ _ ⟨hl,rfl,?_⟩⟩
  rw [physical D₀ g₀ y₀ α _ T₀ ht]
  exact report ha hk (hQ T₀ V hl hd)

theorem compensation (ha : a.lo<a.hi) (hn : 1≤n) (hs : Schedule a J) (hd : 0≤d)
    (hr : oneRadius a (n+1) (n+1) 0 ((lip n:ℝ)*d) J.sum≤r) :
    solves D₀ g₀ y₀ α L hL a n J d r := by
  refine transfer D₀ g₀ y₀ α L hL ha hn (by omega) hs (mul_nonneg (lip_pos n).le hd)
    (fun u V => combine n (decode n) (observations u) V) ?_ hr
  intro T₀ V hl h
  dsimp only
  rw [from_record]
  simpa only [units,List.length_map,hl] using corrected hn h

theorem reference_free (hn : 1≤n) (hs : Schedule a J) (ht : 0<J.sum)
    (hv : Admits a v) (hy : v<a.hi) (hd : 0≤d) (h : d≤budget (n+1) (percent a v)) :
    solves D₀ g₀ y₀ α L hL a n J d (rateGoal a (n+1) J.sum v) :=
  compensation D₀ g₀ y₀ α L hL (hv.1.trans_lt hy) hn hs hd ((rule hn hd ht hv hy).mpr h)

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.transfer
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.compensation
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.reference_free
