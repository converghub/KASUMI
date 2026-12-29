import ImpactStorage
import FVTube

/-! Keep the dependency between the three signed numerical errors.
Their joint set is an affine image of two intervals if the continuum
storage change is known. The estimate uses only the stopped trajectory. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled CompareFV FaceHeat

def CoupledErrors (D r s x y z : ℝ) :=
  |x-D| ≤ r ∧ |z| ≤ s ∧ x+y+z = D

def margin (r s α β γ : ℝ) := |α-β| * r + |β-γ| * s

theorem error_coordinates {D r s x y z : ℝ} :
    CoupledErrors D r s x y z ↔
    ∃ u v, |u| ≤ r ∧ |v| ≤ s ∧ x = D+u ∧ y = v-u ∧ z = -v := by
  constructor
  · rintro ⟨h₁,h₂,e⟩
    refine ⟨x-D,-z,h₁,by rwa [abs_neg],?_,?_,(neg_neg _).symm⟩
    · ring
    linarith only [e]
  rintro ⟨u,v,hu,hv,rfl,rfl,rfl⟩
  exact ⟨by simpa using hu,by simpa using hv,by ring⟩

theorem weighted_error {D r s x y z : ℝ} (h : CoupledErrors D r s x y z) (α β γ : ℝ) :
    |α*x+β*y+γ*z-α*D| ≤ margin r s α β γ := by
  obtain ⟨u,v,hu,hv,rfl,rfl,rfl⟩ := error_coordinates.mp h
  rw [show α*(D+u)+β*(v-u)+γ * -v-α*D = (α-β)*u+(β-γ)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem extremizer (a r : ℝ) (hr : 0 ≤ r) : ∃ u, |u| ≤ r ∧ a*u = |a| * r := by
  rcases le_total 0 a with ha|ha
  · exact ⟨r,(abs_of_nonneg hr).le,by rw [abs_of_nonneg ha]⟩
  exact ⟨-r,by rw [abs_neg,abs_of_nonneg hr],by rw [abs_of_nonpos ha]; ring⟩

theorem optimal_margin (D r s α β γ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    IsLeast {R | ∀ x y z, CoupledErrors D r s x y z → |α*x+β*y+γ*z-α*D| ≤ R}
      (margin r s α β γ) := by
  refine ⟨fun _ _ _ h => weighted_error h α β γ,?_⟩
  intro R h
  obtain ⟨u,hu,p⟩ := extremizer (α-β) r hr
  obtain ⟨v,hv,q⟩ := extremizer (β-γ) s hs
  have b := h (D+u) (v-u) (-v) (error_coordinates.mpr ⟨u,v,hu,hv,rfl,rfl,rfl⟩)
  rw [margin,←p,←q]
  exact le_trans (by linarith only [] : _ ≤ α*(D+u)+β*(v-u)+γ * -v-α*D)
    (le_trans (le_abs_self _) b)

theorem common_weight (r s a : ℝ) : margin r s a a a = 0 := by simp [margin]

variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {q : ℝ → State C P A} {t : ℕ → ℝ}
  {v z : ℕ → State C P A} {N : ℕ} {a e : ℝ} {m : Balance.Ledger}

theorem allocation (hc : Balance.Closed m) (ht : a ≤ e) (h : Trial g M q t v z N a e) :
    let x := Balance.allocation M q t v z N a e m
    (∑ i, x i) = Balance.reading z N m ∧
    x 5 = FaceHeat.internal (q e) - FaceHeat.internal (z 0) - (m.last - m.first) ∧
    x 6 = FaceHeat.internal (v N) - FaceHeat.internal (q e) ∧
    x 7 = FaceHeat.internal (z N) - FaceHeat.internal (v N) ∧
    (x 7 = CompareFV.defect M t z N ↔ FiveTerms.drift M t v z N = 0) := by
  intro x
  obtain ⟨k,_,_,sx,ty,iz,dz⟩ := FiveTerms.compare (Balance.closes hc) ht h
  refine ⟨?_,?_,ty,iz,dz⟩
  · rw [Fin.sum_univ_eight]
    unfold Balance.reading
    rw [k]
    simp [x,Balance.allocation,FiveTerms.Split.sum,FiveTerms.parts,Balance.book,add_assoc]
  rw [h.initial.2]
  exact sx

theorem from_one_path (hc : Balance.Closed m) (ht : a ≤ e) (h : Trial g M q t v z N a e)
    {P₀ : FVTube.Plan C P A} (checked : FVTube.Checked g M t N z P₀)
    (hq : ∀ s ∈ Set.Icc a e, P₀.domain (q s)) (hv : ∀ i, i ≤ N → P₀.domain (v i)) :
    let x := Balance.allocation M q t v z N a e m
    let D := increment z N - (m.last - m.first)
    let p := FVTube.fromPath g M t N z P₀
    CoupledErrors D (FVTube.semiError t N p) (FVTube.beError M t N p) (x 5) (x 6) (x 7) := by
  intro x D p
  obtain ⟨r,s⟩ := FVTube.one_path h checked hq hv
  obtain ⟨_,hx,hy,hz,_⟩ := allocation hc ht h
  apply error_coordinates.mpr
  refine ⟨_,_,r,s,?_,?_,?_⟩
  · unfold D x
    rw [hx,increment]
    ring
  · unfold x
    rw [hy]
    ring
  unfold x
  rw [hz]
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.error_coordinates
#print axioms Kasumi.Impact.Film.weighted_error
#print axioms Kasumi.Impact.Film.extremizer
#print axioms Kasumi.Impact.Film.optimal_margin
#print axioms Kasumi.Impact.Film.common_weight
#print axioms Kasumi.Impact.Film.allocation
#print axioms Kasumi.Impact.Film.from_one_path
