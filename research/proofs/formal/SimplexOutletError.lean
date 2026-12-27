import SimplexOutletCenter
import SimplexClipShift

/-! Transfer from the inward flow of the issued velocity to the inward
flow of the exact discrete solution. The comparison uses the same
predictor, mesh, mobility, and all positive-weight exterior faces. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Type} {d a m n : ℕ}
  {G : Grid C (Fin d)} {V : Volume (Fin d) a} {R : Rule (Fin d) m}
  {s : Solution C (Fin d)} {H : Rule (Fin d) n}
  {f : Side (Fin d)} {L : Scalar (Fin d) → ℝ}

def profileAt (G : Grid C (Fin d)) (R : Rule (Fin d) m) (f : Side (Fin d))
    (e : Occurrence C (Fin d) → Labels (Fin d)) (w : Occurrence C (Fin d) → ℝ)
    (c : C → Coeff (Fin d)) (z : Occurrence C (Fin d)) :=
  faceProfile G z.1 (e z) f (changes G R w z.1) (c z.1)

def inwardAt (G : Grid C (Fin d)) (R : Rule (Fin d) m) (f : Side (Fin d))
    (L : Scalar (Fin d) → ℝ) (e : Occurrence C (Fin d) → Labels (Fin d))
    (w : Occurrence C (Fin d) → ℝ) (c : C → Coeff (Fin d)) (z : Occurrence C (Fin d)) :=
  L (negativePart (profileAt G R f e w c z))

variable {e : Occurrence C (Fin d) → Labels (Fin d)} {z : Occurrence C (Fin d)}

theorem profile_shift (R : Rule (Fin d) m) (he : e z f = z.2)
    (P w : Occurrence C (Fin d) → ℝ) (u c : C → Coeff (Fin d))
    (x : Pt (Fin d)) (hx : OnFace f x) :
    profileAt G R f e P u z x - profileAt G R f e w c z x = fact (d-1)*(P z - w z) := by
  simp only [profileAt,faceProfile,normal_updated _ _ _ (remap_face (e z) hx)]
  simp only [he,changes,increment,localRates,Prod.mk.eta,Fintype.card_fin]
  ring

variable [Nonempty (Fin d)]

theorem profile_continuous (hg : Valid G) (R : Rule (Fin d) m)
    (w : Occurrence C (Fin d) → ℝ) (c : C → Coeff (Fin d)) :
    Continuous (profileAt G R f e w c z) :=
  (poly_contDiff (poly_normal (grid_degree hg R w c z.1) (e z f))).continuous.comp
    (remap_cont (e z))

theorem inward_change (hg : Valid G) (R : Rule (Fin d) m)
    (hL : SideMeasure H f L) (hS : ConstantShift L) (he : e z f = z.2)
    (P w : Occurrence C (Fin d) → ℝ) (u c : C → Coeff (Fin d)) :
    |2*(inwardAt G R f L e P u z - inwardAt G R f L e w c z) + (P z - w z)| ≤
      |P z - w z| :=
  centered_clip hL hS (profile_continuous hg R P u) (profile_continuous hg R w c)
    (profile_shift R he P w u c)

variable [Fintype C] [DecidableEq C] {t : Occurrence C (Fin d) → ℝ} {b : ℝ} {q : C → ℝ}

def totalInward (G : Grid C (Fin d)) (R : Rule (Fin d) m) (f : Side (Fin d))
    (L : Scalar (Fin d) → ℝ) (e : Occurrence C (Fin d) → Labels (Fin d))
    (w : Occurrence C (Fin d) → ℝ) (c : C → Coeff (Fin d)) :=
  ∑ z ∈ outlets G.mate G.mobility, inwardAt G R f L e w c z

def OutletCertificate (G : Grid C (Fin d)) (R : Rule (Fin d) m)
    (t : Occurrence C (Fin d) → ℝ) (q : C → ℝ) (b : ℝ) :=
  0 ≤ b ∧ (∑ z ∈ outlets G.mate G.mobility, G.mobility z) *
    effort G.mate G.mobility (t - graphRates G R q) ≤ b^2

theorem outlet_error (hg : Valid G) (hs : Solved G V R s)
    (hL : SideMeasure H f L) (hS : ConstantShift L)
    (he : ∀ z ∈ outlets G.mate G.mobility, e z f = z.2)
    (ht : Feasible G.mate G.mobility (rawRates G R) t)
    (hb : OutletCertificate G R t q b)
    (w : Occurrence C (Fin d) → ℝ) (c : C → Coeff (Fin d)) :
    let A := outlets G.mate G.mobility
    |totalInward G R f L e (graphRates G R s.1) s.2 - totalInward G R f L e w c +
      outletOffset A t w| ≤ outletRadius A t (graphRates G R q) w b :=
  centered_projection hg.graph (signed_from_solution hg hs) hs.feasible.2.1 ht q hb.1 hb.2
    _ _ _ (fun z hz => inward_change hg R hL hS (he z hz) _ _ _ _)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.profile_shift
#print axioms Kasumi.Simplex.profile_continuous
#print axioms Kasumi.Simplex.inward_change
#print axioms Kasumi.Simplex.outlet_error
