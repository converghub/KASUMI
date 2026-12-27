import BuriedWeakSnapshot

/-! Reference-free conditional recovery from ordinary physical-pressure integrals. Time t is the snapshot time, u is the reporting time. The admissible interval allows reporting before or after the snapshot. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (r : ℝ) (i : I)
    {n : ℕ} (v e : Fin n → ℝ) (t z l : ℝ)

def reduced := fun k => normalizePressure a P.L i t l (v k+l*P.L i)
def radii := fun k => normalizeNoise a t (e k)

def fitsReading (T : Train a) := T.points.length=n ∧
  ∀ k, |v k-physicalReading P T ξ r t z l i k.val| ≤ e k

def consistentReading :=
  ∀ k, compatible a P.L i (reduced P a i v t l k) (radii a e t k)

def dataRadius (u : ℝ) :=
  accountingRadius P a B i (reduced P a i v t l) (radii a e t) u


variable (hc : Continuous P.b) (hb : OpenRect B) (hr : r^2=1)
    (ht : t ∈ times a) (hl : 1/4 ≤ l) (hh : l ≤ 2)
include hc hb hr ht hl hh

theorem fits_iff (T : Train a) :
    fitsReading P a ξ r i v e t z l T ↔
      fitsCurrents P a ξ B r i (reduced P a i v t l) (radii a e t) 0 (window a) T := by
  unfold fitsReading fitsCurrents
  refine and_congr_right fun he => forall_congr' fun k => ?_
  let j : Index T := k.cast he.symm
  exact physical_error P T ξ j B r hc hr (window_pos a) (Subset.refl _) hb i z l hl hh ht
    (v k) (e k)

theorem reading_consistent :
    (∃ T : Train a, fitsReading P a ξ r i v e t z l T) ↔ consistentReading P a i v e t l := by
  rw [consistentReading,←consistency P a ξ B r i _ _ hc hr (window_pos a) (Subset.refl _) hb]
  constructor
  · rintro ⟨T,h⟩
    have hd := (fits_iff P a ξ B r i v e t z l hc hb hr ht hl hh T).mp h
    obtain ⟨p,hp⟩ := finite_data a hd.1
    exact ⟨p,T,hp,hd.2⟩
  rintro ⟨p,T,hp,he⟩
  exact ⟨T,(fits_iff P a ξ B r i v e t z l hc hb hr ht hl hh T).mpr
    ⟨by rw [hp,List.length_ofFn],he⟩⟩

variable (E : ℝ) {u : ℝ} (hu : u ∈ times a)
include hu

theorem measured_bound {T : Train a} (hf : fitsReading P a ξ r i v e t z l T) :
    let s := reduced P a i v t l
    let ε := radii a e t
    accountingError P a B ξ u E (predictQ P a B i s ε u) (predictC P a B i s ε u)
      (predictG P a B i s ε u E) T ≤ dataRadius P a B i v e t l u :=
  accounting_bound P a ξ B r i _ _ E hu hc hr (window_pos a) (Subset.refl _) hb
    ((fits_iff P a ξ B r i v e t z l hc hb hr ht hl hh T).mp hf)

theorem snapshot_minimax (h : consistentReading P a i v e t l) :
    IsLeast {R : ℝ | ∃ Q C G : ℝ, ∀ T : Train a, fitsReading P a ξ r i v e t z l T →
      accountingError P a B ξ u E Q C G T ≤ R} (dataRadius P a B i v e t l u) := by
  simp only [fits_iff P a ξ B r i v e t z l hc hb hr ht hl hh]
  exact accounting_minimax P a ξ B r i _ _ E hu hc hr (window_pos a) (Subset.refl _) hb h

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.fits_iff
#print axioms Kasumi.BuriedWeak.reading_consistent
#print axioms Kasumi.BuriedWeak.measured_bound
#print axioms Kasumi.BuriedWeak.snapshot_minimax
