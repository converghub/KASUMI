import ImpactSecondJoint

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! Exterior and interior tests on the joined strips. Interior tests
vanish only on the actual exterior faces, including the end times.
No vanishing on the internal slip plane is required. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (φ : Bool → Scalar)

structure InteriorTest : Prop where
  clear : ∀ j, Clear j (φ j)
  first : ∀ j (z : X), z 0 = w.start → φ j z = 0
  last : ∀ j (z : X), z 0 = w.finish → φ j z = 0
  west : ∀ j (z : X), z 1 = w.left → φ j z = 0
  east : ∀ j (z : X), z 1 = w.right → φ j z = 0

def testing := four (fun j k => tested d w j k (φ j))
def totalVolume := four (fun j k => volumeSource d w j k (φ j))
def totalFront := 2 * both (fun j => fronts w j (φ j))
def totalJoint := both (fun k => interfaceProduction d w k φ)
def generated := totalVolume d w φ + totalFront w φ + totalJoint d w φ
def first := four (fun j k => (run d w j k).first (φ j))
def last := four (fun j k => (run d w j k).last (φ j))
def outside := four (fun j k => outflow d w j k (φ j))

theorem balance (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) :
    testing d w φ + generated d w φ = last d w φ - first d w φ + outside d w φ := by
  have eqn (j k : Bool) := strip_balance d w j k ho hn ht (hp j)
  simp only [production,net] at eqn
  simp only [testing,generated,totalVolume,totalFront,totalJoint,last,first,outside,four,both]
  linear_combination eqn false false + eqn false true + eqn true false + eqn true true -
    trace_sum d w false φ hc - trace_sum d w true φ hc

theorem no_boundary (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hs : InteriorTest w φ) :
    first d w φ = 0 ∧ last d w φ = 0 ∧ outside d w φ = 0 := by
  have h (j k : Bool) := run_law d w j k ho hn ht (hp j)
  have ha (j k : Bool) := (h j k).initial (hs.first j)
  have he (j k : Bool) := (h j k).terminal (hs.last j)
  have hz (j k : Bool) : outflow d w j k (φ j) = 0 := by
    rw [outflow,(h j k).sides (hs.clear j)]
    simp only [rightFlux,plateWall,faceAt,end_face _ _ _ _ (hs.east j),leftFlux,
      gasWall,Entropy.edge_zero (hs.west j),add_zero,sub_zero]
  simp only [first,last,outside,four,both,ha,he,hz,add_zero,and_self]

theorem fronts_nonneg {ψ : Scalar} (hp : ∀ z, 0 ≤ ψ z) : 0 ≤ fronts w b ψ :=
  add_nonneg (w.production_nonneg hp).1 (add_nonneg
    (mul_nonneg (scaled_span b _ _ _ hp) (S.liquid.production_pos S.water.strong).le)
    (mul_nonneg (scaled_span b _ _ _ hp) (S.water.reflectEntropy_nonneg _)))

theorem rate_nonneg (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (z : X) (hz : z ∈ w.box) : 0 ≤ rate d w b i z := by
  rw [←physical_rate d w b i z hz.2.2.1]
  exact (run_law d w b i ho hn ht (φ := 1) contDiff_const).nonneg z hz

theorem source_nonneg (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    {ψ : Scalar} (hp : ∀ z, 0 ≤ ψ z) : 0 ≤ volumeSource d w b i ψ := by
  have hm : MeasurableSet w.box := by rw [w.box_eq]; exact measurableSet_Icc
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hm] with z hz
  exact mul_nonneg (hp z) (rate_nonneg d w b i ho hn ht z hz)

theorem nonnegative (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (hc : Joined φ) (hφ : ∀ j z, 0 ≤ φ j z) :
    0 ≤ totalVolume d w φ ∧ 0 ≤ totalFront w φ ∧ 0 ≤ totalJoint d w φ := by
  have h (j k : Bool) := source_nonneg d w j k ho hn ht (hφ j)
  have f (j : Bool) := fronts_nonneg w j (hφ j)
  have g (k : Bool) := interface_nonneg d w k φ ho hn hc hφ
  exact ⟨add_nonneg (add_nonneg (h false false) (h false true))
    (add_nonneg (h true false) (h true true)),mul_nonneg zero_le_two
    (add_nonneg (f false) (f true)),add_nonneg (g false) (g true)⟩

theorem interior_balance (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
    (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) (hs : InteriorTest w φ) :
    testing d w φ + generated d w φ = 0 := by
  obtain ⟨ha,he,hf⟩ := no_boundary d w φ ho hn ht hp hs
  rw [balance d w φ ho hn ht hp hc,ha,he,hf,sub_zero,add_zero]

theorem unit_budget (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start) :
    last d w ones - first d w ones + outside d w ones = generated d w ones := by
  have e := balance d w ones ho hn ht (fun _ => contDiff_const) (fun _ => rfl)
  have hz : testing d w ones = 0 := by
    simp [testing,four,both,tested,work,ones,dx,show (1 : Scalar) = fun _ => 1 from rfl]
  rw [hz,zero_add] at e
  exact e.symm

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.balance
#print axioms Kasumi.Impact.Film.Second.no_boundary
#print axioms Kasumi.Impact.Film.Second.fronts_nonneg
#print axioms Kasumi.Impact.Film.Second.rate_nonneg
#print axioms Kasumi.Impact.Film.Second.source_nonneg
#print axioms Kasumi.Impact.Film.Second.nonnegative
#print axioms Kasumi.Impact.Film.Second.interior_balance
#print axioms Kasumi.Impact.Film.Second.unit_budget
