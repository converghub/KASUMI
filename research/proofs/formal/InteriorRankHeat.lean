import InteriorRankUnits

/-! Shock heat is a continuous symmetric scalar target. The complete history fixes the gross input to the six-entry balance. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

open Buried.Moment.Higher Buried.Moment.Higher.Optic BuriedFV
variable {A : Buried.Range} {J : List ℝ} {T : Train A}
variable (D : ℝ) (b₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def heat (A : Buried.Range) (t : ℝ) (f : Fin n → ℝ) :=
  4*t*∑ i, rate (Median.inflate A (f i))

def inflow (Z : History A n) (t : ℝ) :=
  4*t*(Buried.decode A 0 (Lobe.recorded Z) 1+(n+1:ℕ)*3)

theorem heat_continuous (A : Buried.Range) (t : ℝ) (n : ℕ) :
    ContinuousOn (heat A t) (domain n) := by
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_finset_sum
  intro i _
  let V := fun f : Fin n → ℝ => Median.inflate A (f i)
  have hv : Continuous V :=
    continuous_const.add (continuous_const.mul (continuous_apply _))
  exact (((hv.sub continuous_const).pow 2).continuousOn).div
    (hv.add continuous_const).continuousOn (fun f hf => by
      have hp : 0<V f := positive (Median.inflate_admits A (hf.2 i))
      exact ne_of_gt (add_pos hp (by norm_num : (0:ℝ)<3)))

theorem ordered_heat (A : Buried.Range) (t : ℝ) (f : Fin n → ℝ) :
    heat A t (ordered f)=heat A t f := by
  have he := ((ordered_list f).map (fun x => rate (Median.inflate A x))).sum_eq
  rw [List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn] at he
  exact congrArg (fun z => 4*t*z) he

theorem actual_heat (A : Buried.Range) (hf : Boxed f) (ht : t∈Icc 0 (window A)) :
    readShock D b₀ y₀ α L hL (trainOf A hf) t=heat A t f := by
  rw [shock_sum _ _ _ _ _ _ _ _ ht,trainOf,Median.embed,testSum]
  simp only [List.map_map,List.map_ofFn,List.sum_ofFn,Function.comp_def,heat]

theorem original_row (ha : A.lo<A.hi) (T : Train A) :
    (Lobe.units T).map (Median.inflate A)=T.points := by
  have he : Median.inflate A ∘ percent A=id := by
    funext p
    rw [Function.comp_apply,Median.inflate,percent,mul_div_cancel₀ _ (sub_pos.mpr ha).ne']
    exact add_sub_cancel _ _
  rw [Lobe.units,List.map_map,he,List.map_id]

theorem row_heat (ha : A.lo<A.hi) (hl : T.points.length=n) (ht : t∈Icc 0 (window A)) :
    readShock D b₀ y₀ α L hL T t=heat A t (ordered (unpack n (Lobe.units T))) := by
  have hp : (Lobe.units T).length=n := by simpa only [Lobe.units,List.length_map] using hl
  rw [shock_sum _ _ _ _ _ _ _ _ ht,ordered_heat,heat]
  have hu : T.points=(List.ofFn (unpack n (Lobe.units T))).map (Median.inflate A) := by
    rw [unpack_exact hp,original_row ha]
  rw [hu,testSum,List.map_map,List.map_ofFn,List.sum_ofFn]
  rfl

theorem observed_inflow (hn : 1≤n) (hl : T.points.length=n+1) (t : ℝ) :
    gross T t=inflow (history D b₀ y₀ α L hL T n) t := by
  rw [gross,inflow,Lobe.measured_history _ _ _ _ _ _ T hn,test_add,test_constant,hl]
  simp [powers,testSum]

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.heat_continuous
#print axioms Kasumi.InteriorRank.ordered_heat
#print axioms Kasumi.InteriorRank.actual_heat
#print axioms Kasumi.InteriorRank.original_row
#print axioms Kasumi.InteriorRank.row_heat
#print axioms Kasumi.InteriorRank.observed_inflow
