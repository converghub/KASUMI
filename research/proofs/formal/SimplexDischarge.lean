import SimplexPartitions

/-! Combine exact clipping intervals for the issued field with
the graph uncertainty. No exact solution is needed to compute either
endpoint or to test the midpoint against a prescribed tolerance. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Type} [Fintype C] [DecidableEq C] {d m n k : ℕ}
  {G : Grid C (Fin d)} {V : Volume (Fin d) k} {R : Rule (Fin d) m}
  {s : Solution C (Fin d)} {H : Rule (Fin d) n}
  {f : Side (Fin d)} {L : Scalar (Fin d) → ℝ}
  {e : Occurrence C (Fin d) → Labels (Fin d)} {t w : Occurrence C (Fin d) → ℝ}
  {c : C → Coeff (Fin d)} {r : ℝ} {q : C → ℝ} {a b D : ℤ}

def estimateIn (a b D : ℤ) (offset : ℝ) := ((a:ℝ)/D + (b:ℝ)/D)/2 - offset
def errorIn (a b D : ℤ) (radius : ℝ) := ((b:ℝ)/D - (a:ℝ)/D)/2 + radius

structure BackflowGuarantee (a b D : ℤ) (issued exact offset radius : ℝ) : Prop where
  issuedBounds : Enclosed a b D issued
  correctedLow : (a:ℝ)/D - offset - radius ≤ exact
  correctedHigh : exact ≤ (b:ℝ)/D - offset + radius
  accuracy : |estimateIn a b D offset - exact| ≤ errorIn a b D radius

theorem combine_backflow {issued exact offset radius : ℝ} (h : Enclosed a b D issued)
    (he : |exact - issued + offset| ≤ radius) :
    BackflowGuarantee a b D issued exact offset radius := by
  obtain ⟨hl,hu⟩ := enclosed_bounds h
  obtain ⟨hl',hu'⟩ := abs_le.mp he
  refine ⟨h,by linarith,by linarith,?_⟩
  rw [estimateIn,errorIn,abs_le]
  constructor <;> linarith

def Guarantee (G : Grid C (Fin d)) (R : Rule (Fin d) m) (f : Side (Fin d))
    (L : Scalar (Fin d) → ℝ) (e : Occurrence C (Fin d) → Labels (Fin d))
    (w : Occurrence C (Fin d) → ℝ) (c : C → Coeff (Fin d)) (s : Solution C (Fin d))
    (t : Occurrence C (Fin d) → ℝ) (q : C → ℝ) (r : ℝ) (a b D : ℤ) :=
  let A := outlets G.mate G.mobility
  BackflowGuarantee a b D (totalInward G R f L e w c)
    (totalInward G R f L e (graphRates G R s.1) s.2)
    (outletOffset A t w) (outletRadius A t (graphRates G R q) w r)

theorem discharge [Nonempty (Fin d)] (hg : Valid G) (hs : Solved G V R s)
    (hL : SideMeasure H f L) (hS : ConstantShift L)
    (he : ∀ z ∈ outlets G.mate G.mobility, e z f = z.2)
    (ht : Feasible G.mate G.mobility (rawRates G R) t)
    (hr : OutletCertificate G R t q r)
    {E : Occurrence C (Fin d) → ℤ → ℤ → Prop}
    (hc : ∀ {z i j}, E z i j → Enclosed i j D (inwardAt G R f L e w c z))
    (h : Partitions (outlets G.mate G.mobility) E a b) :
    Guarantee G R f L e w c s t q r a b D :=
  combine_backflow (partitions_checked (fun _ hz => hc hz) h)
    (outlet_error hg hs hL hS he ht hr w c)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.combine_backflow
#print axioms Kasumi.Simplex.discharge
