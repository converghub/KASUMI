import HermiteData

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} {a : Range} {s ε : ℝ} {P R : ℕ → ℝ} {ps : List ℝ}
open SlipShock (I)
variable {A : Train a} (D : ℝ) (b : ℝ → ℝ) (y α : ℝ)
  (hn : 0 < N) (hs : 0 ≤ s)
variable {c d : ℝ} (h₀ : R 0=4*N)

def floorP (a : Range) (N : ℕ) := (a.lo+3)^N
def ceilingP (a : Range) (N : ℕ) := (a.hi+3)^N
def slope (a : Range) (N : ℕ) (s : ℝ) := 2*lag a s*N
def Slice (a : Range) (N : ℕ) (s ε : ℝ) (R : ℕ → ℝ) (c : ℝ) : Prop :=
  c ∈ Set.Icc (floorP a N) (ceilingP a N) ∧
  slope a N s *|c-computed a N s R N| ≤ ε ∧
  Feasible a N (put N (computed a N s R) c)

def FitsScan (A : Train a) (N : ℕ) (s ε : ℝ) (R : ℕ → ℝ) :=
  A.points.length=N ∧ Agrees D b y α A s N R ∧ |scan D b y α A s N-R N| ≤ ε

theorem floor_pos (a : Range) (N : ℕ) : 0 < floorP a N :=
  pow_pos (by linarith only [a.strong]) _

theorem interval (ps : List ℝ) (hp : ∀ p ∈ ps, Admits a p) :
    coeffs ps ps.length ∈ Set.Icc (floorP a ps.length) (ceilingP a ps.length) := by
  induction ps with
  | nil => simp [floorP,ceilingP,coeffs]
  | cons p ps ih =>
    rw [Kasumi.Buried.top,List.length_cons,floorP,ceilingP,pow_succ',pow_succ']
    have hh := hp p List.mem_cons_self
    have hv := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have h₁ := floor_pos a ps.length
    exact ⟨mul_le_mul (add_le_add_right hh.1 3) hv.1 h₁.le (by linarith only [strong hh]),
      mul_le_mul (add_le_add_right hh.2 3) hv.2 (h₁.le.trans hv.1) (by linarith only [a.valid,a.strong])⟩

theorem coeff_put (hA : A.points.length=N) (v : ℕ → ℝ)
    (h : ∀ j < N, v j = coeffs A.points j) :
    ∀ j, coeffs A.points j = put N v (product A) j := by
  intro j
  rcases lt_trichotomy j N with hj|hj|hj
  · rw [fixed _ _ _ hj,h _ hj]
  · rw [hj,final,product,hA]
  simp [put,Kasumi.Buried.above _ _ (hA.trans_lt hj),not_lt.mpr hj.le,hj.ne']

include hs hn
theorem scale_pos : 0 < slope a N s := by
  have hp := lag_pos a hs
  unfold slope
  positivity

include h₀
theorem enters (h : FitsScan D b y α A N s ε R) :
    Slice a N s ε R (product A) := by
  obtain ⟨hA,hx,hy⟩ := h
  have hv := (prefix_iff D b y α hs h₀ hA).mp hx
  rw [distance D b y α hn hs hA hx] at hy
  refine ⟨?_,hy,sound hA (coeff_put hA _ hv)⟩
  exact hA ▸ interval A.points A.valid

theorem slice_iff :
    Slice a N s ε R c ↔ ∃ A : Train a, FitsScan D b y α A N s ε R ∧ c=product A := by
  refine ⟨?_,fun ⟨A,h,e⟩ => e.symm ▸ enters D b y α hn hs h₀ h⟩
  rintro ⟨_,hy,hp⟩
  obtain ⟨B,hB,he⟩ := (feasible_iff hn (monic _ _ (origin N _) hn)).mp hp
  have hx := (prefix_iff D b y α hs h₀ hB).mpr
    (fun j hj => by rw [he,fixed _ _ _ hj]; rfl)
  have hc : c=product B := by rw [product,hB,he,final]
  refine ⟨B,⟨hB,hx,?_⟩,hc⟩
  rw [distance D b y α hn hs hB hx,←hc]
  exact hy

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.floor_pos
#print axioms Kasumi.Buried.Hermite.interval
#print axioms Kasumi.Buried.Hermite.coeff_put
#print axioms Kasumi.Buried.Hermite.scale_pos
#print axioms Kasumi.Buried.Hermite.enters
#print axioms Kasumi.Buried.Hermite.slice_iff
