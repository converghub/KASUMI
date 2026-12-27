import SimplexRealMean
import SimplexAlias

/-! Local real-arithmetic result for a curved cell with oriented
geometry, an exactly balanced target, and quadratures of sufficient
degree. The physical representative exists at each point. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {F u : Field I} {A : Tensor I} {Z : Scalar I} {a b : ℕ}

def Cell (F : Field I) (A : Tensor I) (Z : Scalar I) (u : Field I)
    (V : Volume I a) (R : Rule I b) (target : Side I → ℝ) (c : Coeff I) :=
  let δ := increment target (faceRate R A u)
  let w := transport F Z u δ c
  let v := updated (applyMatrix A u) δ c
  (∀ r, assembled c r = weighted A u (node r)) ∧
  faceRate R A w = target ∧ divergence v = (fun _ => 0) ∧
  (∀ x, Inside x → 0 < Z x ∧ geomDiv A Z w x = 0 ∧
    ∃ U, Represents F w U x ∧ divergence U (point F x) = 0) ∧
  (∀ p q, Poly 2 p → Poly 2 q →
    skew V R v p q = integrate V (fun x => p x * advect v q x))

theorem cell [Nonempty I] (g : Geometry F A Z) (hz : ∀ x, Inside x → 0 < Z x)
    (hu : ∀ i, Poly 2 (u i)) (V : Volume I a) (R : Rule I b)
    (hV : Fintype.card I + 4 ≤ a) (hR : Fintype.card I + 5 ≤ b)
    (target : Side I → ℝ) (ht : incidence target = 0) :
    ∃! c, Cell F A Z u V R target c := by
  let d := Fintype.card I
  let S : Faces I := restrictRule R (by omega)
  have hv := poly_pull g hu
  have hn : d ≠ 0 := Fintype.card_ne_zero
  obtain ⟨c,hc,hunique⟩ := assembled_result (I := I) hn
    (fun r => weighted A u (node r))
  have hs : ∀ r, assembled c r = divergence (applyMatrix A u) (node r) := by
    rw [poly_piola g hu]; exact congrFun hc
  obtain ⟨_,hd⟩ := balanced hn S hv target ht c hs
  let δ := increment target (faceRate R A u)
  let w := transport F Z u δ c
  let v := updated (applyMatrix A u) δ c
  change divergence v = (fun _ => 0) at hd
  have he (x : Pt I) (hx : Inside x) : geomDiv A Z w x = 0 := by
    unfold w
    rw [geomDiv,transport_piola g (hz x hx).ne' hu]
    change divergence v x / _ = _
    rw [hd,zero_div]
  refine ⟨c,⟨congrFun hc,?_,hd,?_,?_⟩,fun _ h => hunique _ (funext h.1)⟩
  · funext f
    rw [transport_rate g (fun x hx => (hz x hx).ne')]
    simp [increment]
  · intro x hx
    obtain ⟨U,hU⟩ := transport_representation g (hz x hx).ne' hu δ c
    exact ⟨hz x hx,he x hx,U,hU,(physical_div g (hz x hx).ne' hU).symm.trans (he x hx)⟩
  · intro p q hp hq
    exact consistent_skew V R (poly_updated hv δ c) hp hq hd (by omega) (by omega)

theorem cell2 {F u : Field Plane} (hF : ∀ i, Poly 2 (F i)) (hu : ∀ i, Poly 2 (u i))
    {J : Corners Plane ℤ} {s : ℝ} (hs : 0 < s) (hJ : Scaled F J s)
    {σ l r : ℤ} (H : Oriented (mixed2 J) σ l r) (target : Side Plane → ℝ)
    (ht : incidence target = 0) :
    ∃! c, Cell F (fun i j x => σ * adj2 F i j x) (fun x => σ * det2 F x)
      u planeVolume4 planeRule4 target c :=
  cell (orient (geometry2 hF) σ) (fun _ hx => (orientation2 hF hs hJ H hx).1)
    hu planeVolume4 planeRule4 (by decide) (by decide) target ht

theorem cell3 {F u : Field Space} (hF : ∀ i, Poly 2 (F i)) (hu : ∀ i, Poly 2 (u i))
    {J : Corners Space ℤ} {s : ℝ} (hs : 0 < s) (hJ : Scaled F J s)
    {σ l r : ℤ} (H : Oriented (mixed3 J) σ l r) (target : Side Space → ℝ)
    (ht : incidence target = 0) :
    ∃! c, Cell F (fun i j x => σ * adj3 F i j x) (fun x => σ * det3 F x)
      u spaceVolume4 spaceRule5 target c :=
  cell (orient (geometry3 hF) σ) (fun _ hx => (orientation3 hF hs hJ H hx).1)
    hu spaceVolume4 spaceRule5 (by decide) (by decide) target ht

end Kasumi.Simplex

#print axioms Kasumi.Simplex.cell
#print axioms Kasumi.Simplex.cell2
#print axioms Kasumi.Simplex.cell3
