import BuriedFVFiltering
import BuriedGap

/-! A train of tiles is projected into a single coarse volume 4N. The empty sum is allowed only in identities. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

def volumeOf (T : Train a) : ℝ := 4*T.points.length
def gross (T : Train a) (t : ℝ) := 4*t*testSum T.points (fun p => p+3)
def trainSpace (T : Train a) (H : List ℝ) :=
  T.points.length*changeExact a H.sum - gross T H.sum

theorem projected_train (ht : t ∈ Icc 0 (window a)) :
    ConservesAverage (volumeOf T) (Buried.read D b y α T t) (shadow a D (b y) α t) L hL := by
  have he (ψ : Gauge) (c : ℝ)
      (hw : ∀ p (u : Admits a p), cell u D b y α t ψ = 4*c) :
      Buried.read D b y α T t ψ = volumeOf T*c := by
    rw [Buried.read,transform _ _ (fun _ => 4*c) hw,test_constant,volumeOf]
    ring
  exact ⟨fun i => he _ _ (fun _ u => mass_projection D α b y i u ht),
    fun i k => he _ _ (fun _ u => momentum_projection D α b y i u ht k),
    fun i => he _ _ (fun _ u => energy_projection D α L hL b y i u ht)⟩

theorem unique_average {q r : Cell} {vol : ℝ} {Q : Gauge → ℝ} (hv : 0 < vol)
    (hq : ConservesAverage vol Q q L hL) (hr : ConservesAverage vol Q r L hL) : q=r :=
  conserved_recovery L hL
    (fun i => mul_left_cancel₀ hv.ne' ((hq.1 i).symm.trans (hr.1 i)))
    (fun i k => mul_left_cancel₀ hv.ne' ((hq.2.1 i k).symm.trans (hr.2.1 i k)))
    (fun i => mul_left_cancel₀ hv.ne' ((hq.2.2 i).symm.trans (hr.2.2 i)))

theorem projected_iff (ht : t ∈ Icc 0 (window a)) (hn : 0 < T.points.length) (q : Cell) :
    ConservesAverage (volumeOf T) (Buried.read D b y α T t) q L hL ↔ q = shadow a D (b y) α t :=
  ⟨fun he => unique_average L hL (by unfold volumeOf; positivity) he
    (projected_train D α L hL b y T ht),fun he => he.symm ▸ projected_train D α L hL b y T ht⟩

theorem train_store (t : ℝ) (i : I) :
    readEnergy D b y α L hL i T t =
    T.points.length*(4*(j i+L i))+2*j i*lag a t*testSum T.points (fun p => p+3) := by
  rw [readEnergy,transform _ _ (fun p => 4*(j i+L i)+2*j i*lag a t*(p+3)),
    test_add,test_constant,test_scale]
  intro p h
  rw [stored]
  ring

theorem train_increase (t : ℝ) :
    (∑ i, readEnergy D b y α L hL i T t)-(∑ i, readEnergy D b y α L hL i T 0) =
      gross T t := by
  norm_num [Fin.sum_univ_three,train_store,j,gross,lag]
  ring

theorem gross_form (t : ℝ) :
    gross T t = 4*t*(testSum T.points (fun p => 1*p+(-1))+4*T.points.length) := by
  have he : (fun p : ℝ => p+3) = fun p => (1*p+(-1))+4 := by funext p; ring
  rw [gross,he,test_add,test_constant]
  ring

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.projected_train
#print axioms Kasumi.BuriedFV.unique_average
#print axioms Kasumi.BuriedFV.projected_iff
#print axioms Kasumi.BuriedFV.train_store
#print axioms Kasumi.BuriedFV.train_increase
#print axioms Kasumi.BuriedFV.gross_form
