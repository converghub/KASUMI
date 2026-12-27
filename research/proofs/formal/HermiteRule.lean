import HermiteAccuracy

/-! A finite number of bisections suffices for every positive excess above the best defensible heat radius. This does not assert exact finite recovery of irrational endpoints. -/
noncomputable section
namespace Kasumi.Buried.Hermite
open scoped ComplexConjugate
variable {N : ℕ} {a : Range} {s ε : ℝ} {P R : ℕ → ℝ} {ps : List ℝ}
open SlipShock (I)
variable {A : Train a} (D : ℝ) (b : ℝ → ℝ) (y α : ℝ)
  (hn : 0 < N) (hs : 0 ≤ s)
variable {c d : ℝ} (h₀ : R 0=4*N)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) {t : ℝ}
  (ht : t ∈ Set.Icc 0 (window a)) (hn₂ : 2 ≤ N)
variable {l u : ℝ} (h : Limits a N s ε R l u)

def radius (E : Cut.Box ℝ) := (E.2-E.1)/2
def depth (cost η : ℝ) := Nat.log 2 ⌈cost/η⌉₊+1

theorem enough (cost : ℝ) {η : ℝ} (hη : 0 < η) : cost/2^(depth cost η) < η := by
  have hh := Nat.lt_pow_succ_log_self (b:=2) (by decide) ⌈cost/η⌉₊
  have he : (⌈cost/η⌉₊:ℝ) < 2^(depth cost η) := by
    unfold depth
    exact_mod_cast hh
  have hs₁ := (Nat.le_ceil _).trans_lt he
  rw [div_lt_iff₀ hη] at hs₁
  exact (div_lt_iff₀ (by positivity)).mpr (hs₁.trans_eq (mul_comm ..))

include h ht hs hn₂
theorem radius_error (k : ℕ) :
    radius (enclosure a N s t ε R k) - (heat a N s t R l-heat a N s t R u)/2 ∈
      Set.Icc 0 (resolutionCost a N s t ε R/2^k) := by
  obtain ⟨hx,hy⟩ := endpoints h (by omega) hs ht.1 k
  unfold radius
  exact ⟨by linarith only [hx.1,hy.1],by linarith only [hx.2,hy.2]⟩

include h₀
theorem certified (k : ℕ) (hA : FitsScan D b y α A N s ε R) :
    |readShock D b y α L hL A t-Cut.mid (enclosure a N s t ε R k)| ≤
      radius (enclosure a N s t ε R k) := by
  obtain ⟨hx,hy⟩ := endpoints h (by omega) hs ht.1 k
  have hq := (range_exact D b y α hs h₀ L hL ht hn₂ h _).mp ⟨_,hA,rfl⟩
  unfold Cut.mid radius
  exact abs_le.mpr ⟨by linarith only [hx.1,hq.1],by linarith only [hy.1,hq.2]⟩

theorem within_any {η : ℝ} (hη : 0 < η) :
    let k := depth (resolutionCost a N s t ε R) η
    let E := enclosure a N s t ε R k
    (∀ A : Train a, FitsScan D b y α A N s ε R →
      |readShock D b y α L hL A t-Cut.mid E| ≤ radius E) ∧
    (∀ x K, (∀ A : Train a, FitsScan D b y α A N s ε R →
      |readShock D b y α L hL A t-x| ≤ K) → radius E < K+η) := by
  intro k E
  refine ⟨fun A hA => certified D b y α hs h₀ L hL ht hn₂ h k hA,?_⟩
  intro x K hx
  have hc := (conditional D b y α hs h₀ L hL ht hn₂ h x K).mp hx
  have hr := (radius_error hs ht hn₂ h k).2
  have he : resolutionCost a N s t ε R/2^k < η := enough _ hη
  unfold E
  linarith only [hc,hr,he,abs_nonneg (x-(heat a N s t R l+heat a N s t R u)/2)]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.enough
#print axioms Kasumi.Buried.Hermite.radius_error
#print axioms Kasumi.Buried.Hermite.certified
#print axioms Kasumi.Buried.Hermite.within_any
