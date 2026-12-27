import HermiteAdmissible

noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} {a : Range} {s ε : ℝ} {P R : ℕ → ℝ} {ps : List ℝ}
open SlipShock (I)
variable {A : Train a} (D : ℝ) (b : ℝ → ℝ) (y α : ℝ)
  (hn : 0 < N) (hs : 0 ≤ s)
variable {c d : ℝ} (h₀ : R 0=4*N)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) {t : ℝ}
  (ht : t ∈ Set.Icc 0 (window a)) (hn₂ : 2 ≤ N)

def intercept (a : Range) (N : ℕ) (s t : ℝ) (R : ℕ → ℝ) :=
  4*t*(decode a s R 1-5*N)
def numerator (a : Range) (N : ℕ) (s t : ℝ) (R : ℕ → ℝ) :=
  64*t*computed a N s R (N-1)
def heat (a : Range) (N : ℕ) (s t : ℝ) (R : ℕ → ℝ) (c : ℝ) :=
  intercept a N s t R+numerator a N s t R/c
def caloric (a : Range) (N : ℕ) (s t : ℝ) (R : ℕ → ℝ) :=
  4*t*(decode a s R 1+3*N)

theorem explicit_rates (hA : A.points.length=N) :
    testSum A.points rate = powers A.points 1-5*N+16*(coeffs A.points (N-1)/product A) ∨ N=0 := by
  cases N with
  | zero => exact .inr rfl
  | succ n =>
    have h := (ratio_inverse A.points (fun _ hp => strong (A.valid _ hp))).symm
    rw [ratio,hA,penultimate] at h
    left
    rw [rates_rewritten,h,test_add,test_constant,product,hA]
    simp only [powers,pow_one,show HMul.hMul (1:ℝ)=(fun x : ℝ => x) by funext x; exact one_mul x,one_mul,Nat.add_sub_cancel]
    ring

include hs ht hn₂
theorem thermal (h : FitsScan D b y α A N s ε R) :
    readShock D b y α L hL A t = heat a N s t R (product A) ∧
    readDrag D b y α A t = 16*t*N ∧
    readWork D b y α L hL A t = caloric a N s t R - 16*t*N-heat a N s t R (product A) := by
  obtain ⟨hA,hx,_⟩ := h
  have hv := (scan_iff D b y α hs).mp hx
  have hN : N-1 < N := by omega
  have h₁ : computed a N s R (N-1) = coeffs A.points (N-1) := by
    rw [computed,row_of_coeff _ hN.le]
    exact previous _ (fun i hi => hv i (hi.trans_lt hN)) _ le_rfl
  have hr := (explicit_rates hA).resolve_right (by omega)
  rw [shock_sum _ _ _ _ _ _ _ _ ht,drag_sum _ _ _ _ _ _ ht,work_sum _ _ _ _ _ _ _ _ ht,
    hr,heat,intercept,numerator,caloric,hv 1 (by omega),h₁,test_add,test_constant,hA]
  simp only [powers,pow_one,show HMul.hMul (1:ℝ)=(fun x : ℝ => x) by funext x; exact one_mul x,one_mul]
  exact ⟨by ring,by ring,by ring⟩

include h₀ in
theorem heat_range (q : ℝ) :
    (∃ A : Train a, FitsScan D b y α A N s ε R ∧ q=readShock D b y α L hL A t) ↔
    (∃ c, Slice a N s ε R c ∧ q=heat a N s t R c) := by
  have he := @slice_iff N a s ε R D b y α (by omega) hs
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨_,(he h₀).mpr ⟨_,hA,rfl⟩,(thermal D b y α hs L hL ht hn₂ hA).1⟩
  rintro ⟨c,hc,rfl⟩
  obtain ⟨A,hA,rfl⟩ := (he h₀).mp hc
  exact ⟨A,hA,(thermal D b y α hs L hL ht hn₂ hA).1.symm⟩

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.explicit_rates
#print axioms Kasumi.Buried.Hermite.thermal
#print axioms Kasumi.Buried.Hermite.heat_range
