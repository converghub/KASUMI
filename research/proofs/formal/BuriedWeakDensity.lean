import BuriedWeakUnit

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

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (i : I) (B : Rect) (t₀ t₁ : ℝ)

theorem unit_stock (ht : t ∈ times a) (hc : Continuous P.b) (z : ℝ) :
    stock P T ξ i .internal oneTest B t =
      area B*readEnergy P.D P.b z P.α P.L P.hL i T t := by
  rw [stock,spatial_eq P T ξ (inventory_regular hc i .internal oneTest B) ht,
    readEnergy,transform _ _ (fun p => 4*(j i+P.L i)+2*j i*(p+3)*lag a t)
      (fun _ h => stored h P.D P.b z P.α P.L P.hL i t),
    ←flat_sum,Finset.mul_sum,foldTrain]
  apply Finset.sum_congr rfl
  intro k _
  rw [constant_stock_tile _ _ _ _ _ _ z,stored]

theorem unit_drag_tile (h : Admits a p) (c : ℝ) (ht : t ∈ times a) :
    foldPair P h c (block P.D (dragKernel i oneTest B) t) = 4*j i*area B := by
  simp only [foldPair,foldHalf,block,dragKernel,dragMass,constant_weight,
    intervalIntegral.integral_const,smul_eq_mul,middle,inlet,buffer,ambient,quiet,
    shock,contact,movingEdge,fixed,outer,mul_assoc,law_thin ht]
  linear_combination 4*j i*area B*reciprocal ht.1

theorem unit_work_tile (h : Admits a p) (c : ℝ) (ht : t ∈ times a) :
    foldPair P h c (block P.D (workKernel P i oneTest B) t) = 2*(P.L i-j i)*area B := by
  simp only [foldPair,foldHalf,block,workKernel,workMass,constant_weight,
    intervalIntegral.integral_const,smul_eq_mul,middle,inlet,buffer,ambient,quiet,
    shock,contact,movingEdge,fixed,outer]
  linear_combination 2*(P.L i-j i)*area B*reciprocal ht.1

variable {t₀ t₁} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj
theorem uniform_integral {f : Kernel} {A : ℝ} (hf : SmoothKernel f)
    (ha : ∀ p (h : Admits a p) c t, t ∈ times a → foldPair P h c (block P.D f t) = A) :
    spacetime P T ξ f t₀ t₁ = (t₁-t₀)*(T.points.length*A) := by
  have he : (∫ _ in t₀..t₁, T.points.length*A) = (t₁-t₀)*(T.points.length*A) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
  rw [←he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  rw [spatial_eq P T ξ hf (hj h)]
  simp only [foldTrain,ha _ _ _ _ (hj h),Finset.sum_const,Finset.card_univ,
    Index,Fintype.card_fin,nsmul_eq_mul]

theorem unit_drag :
    bulkDrag P T ξ i oneTest B t₀ t₁ = (t₁-t₀)*(T.points.length*(4*j i*area B)) :=
  uniform_integral P T ξ ht hj (drag_regular i oneTest B)
    (fun _ h c _ hs => unit_drag_tile P i B h c hs)

theorem unit_work :
    bulkWork P T ξ i oneTest B t₀ t₁ =
      (t₁-t₀)*(T.points.length*(2*(P.L i-j i)*area B)) :=
  uniform_integral P T ξ ht hj (work_regular P i oneTest B)
    (fun _ h c _ hs => unit_work_tile P i B h c hs)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.unit_stock
#print axioms Kasumi.BuriedWeak.unit_drag_tile
#print axioms Kasumi.BuriedWeak.unit_work_tile
#print axioms Kasumi.BuriedWeak.uniform_integral
#print axioms Kasumi.BuriedWeak.unit_drag
#print axioms Kasumi.BuriedWeak.unit_work
