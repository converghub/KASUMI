import BridgeGauss
import BridgeAirChart
import BridgePairChart
import BridgeBulk

/-! Four-dimensional integration by parts for every test function with
continuous coordinate derivatives, in a chart fixed to the interface. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set MeasureTheory
open Finset (sum_add_distrib sum_mul)

structure Weight where
  val : Point → ℝ
  grad : Vector
  cont : Continuous val
  regular : ∀ b, Continuous (grad b)
  diff : ∀ p b, HasDerivAt (fun s => val (vary p b s)) (grad b p) (place p b)

def flux (F : Vector) (φ : Weight) : Vector := fun b p => F b p * φ.val p

def derivFlux (F R : Vector) (φ : Weight) : Vector :=
  fun b p => F b p * φ.grad b p + R b p * φ.val p

theorem weighted_column {F R : Vector} {p : Point} (φ : Weight) (h : Column F R p) :
    Column (flux F φ) (derivFlux F R φ) p := by
  refine ⟨fun b => (h.flux b).mul φ.cont.continuousAt,fun b =>
    ((h.flux b).mul (φ.regular b).continuousAt).add ((h.rate b).mul φ.cont.continuousAt),?_⟩
  intro b
  simpa only [flux,derivFlux,vary_self,add_comm] using (h.derivative b).mul (φ.diff p b)

theorem ae_box (B : Slab) (l r : ℝ) : ∀ᵐ p ∂box B l r, p ∈ region B l r := by
  unfold box rect
  rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
  exact (ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod
    (measurableSet_Ioc.prod measurableSet_Ioc))).mono
    (fun _ h => prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) h)

def kernel (V A : ℝ) (i : D) (m : Component) (u : Field) (φ : Weight) (p : Point) :=
  (∑ b, transport V i m u b p * φ.grad b p) + rhs A i m (u p.1.1 (point V p)) * φ.val p

theorem chart (s : Stream) (V A c : ℝ) (i : D) (m : Component) :
    ∃ R : Vector, ∀ p : Point, Bracket s.T A (d p.1.1) (slip c p.1.1) →
      Column (transport V i m (layer s V A (slip c))) R p ∧
      (∑ b, R b p) = rhs A i m (layer s V A (slip c) p.1.1 (point V p)) := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨R,h⟩ := air_chart s V A c m
    exact ⟨R,fun p hp => ⟨(h p).1,(h p).2.trans (gas_source hp V (point V p) m).symm⟩⟩
  exact pair_chart s V A c i hi m

def normalTest (V : ℝ) (i : D) (m : Component) (u : Field) (φ : Weight) :=
  flux (transport V i m u) φ timeX

theorem slab_balance {B : Slab} {s : Stream} {A c l r : ℝ} (V : ℝ) (i : D)
    (m : Component) (φ : Weight) (hl : l ≤ r)
    (ht : ∀ t ∈ Icc 0 B.T, Bracket s.T A (d t) (slip c t))
    (hz : ∀ p, rim B p → φ.val p = 0) :
    let u := layer s V A (slip c)
    let F := normalTest V i m u φ
    (∫ p, kernel V A i m u φ p ∂box B l r) = face B F r - face B F l ∧
      ∀ a, ContinuousOn F (region B a a) := by
  obtain ⟨R,h⟩ := chart s V A c i m
  have hc (p : Point) (hp : p.1.1 ∈ Icc 0 B.T) := weighted_column φ (h p (ht _ hp)).1
  constructor
  · refine Eq.trans ?_ (gauss B l r hl _ _ (fun p hp => hc p hp.1.1)
      (fun p _ hr b => by simp only [flux,hz p hr,mul_zero]))
    refine integral_congr_ae ((ae_box B l r).mono ?_)
    intro p hp
    simp only [kernel,derivFlux,sum_add_distrib,← sum_mul,(h p (ht _ hp.1.1)).2]
  exact fun _ p hp => ((hc p hp.1.1).flux timeX).continuousWithinAt

theorem face_sub {B : Slab} {f g : Point → ℝ}
    (hf : ContinuousOn f (region B 0 0)) (hg : ContinuousOn g (region B 0 0)) :
    face B (fun p => f p - g p) 0 = face B f 0 - face B g 0 := by
  unfold face
  rw [← integral_sub (face_integrable B 0 _ hf) (face_integrable B 0 _ hg)]
  refine integral_congr_ae ((ae_rect B.y0 B.y1 B.z0 B.z1).mono ?_)
  intro yz hyz
  have hi (k : Point → ℝ) (hk : ContinuousOn k (region B 0 0)) :
      IntervalIntegrable (fun t => k ((t,0),yz)) volume 0 B.T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le B.orderedT]
    exact hk.comp (((continuous_id.prodMk continuous_const).prodMk
      continuous_const).continuousOn) (fun _ h => ⟨⟨h,le_rfl,le_rfl⟩,hyz⟩)
  exact intervalIntegral.integral_sub (hi _ hf) (hi _ hg)

end Kasumi.Bridge
#print axioms Kasumi.Bridge.weighted_column
#print axioms Kasumi.Bridge.ae_box
#print axioms Kasumi.Bridge.chart
#print axioms Kasumi.Bridge.slab_balance
#print axioms Kasumi.Bridge.face_sub
