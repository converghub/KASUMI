import BuriedWeakFold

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

variable (P : Setup) (T : Train a) (ξ : ℝ) (h : Admits a p) (c r : ℝ)

def block (D : ℝ) (f : Kernel) (t : ℝ) : Block :=
  fun c r l u w => ∫ x in l.pos t..u.pos t, f t (lab D c r t x) w (r*x)

def onWindow (D : ℝ) (f s : Kernel) (t₀ t₁ : ℝ) : Block :=
  fun c r l u w =>
    (∫ t in t₀..t₁, block D f t c r l u w) +
    block D s t₀ c r l u w - block D s t₁ c r l u w

theorem fold_congr {S S' : Block}
    (he : ∀ c r l b, ∀ {w : Buried.Field}, Global w → S c r l b w=S' c r l b w) :
    foldTrain P T ξ S = foldTrain P T ξ S' := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [foldPair,foldHalf,he _ _ _ _ (global_middle _ _),
    he _ _ _ _ (global_inlet _ _ _),he _ _ _ _ (global_buffer _ _ _),
    he _ _ _ _ (global_ambient _)]

theorem across_strip (B : Rect) (l u : Wall) (t₀ t₁ : ℝ) {f : Cross → ℝ → ℝ → ℝ}
    (hf : Continuous fun q : (Cross × ℝ) × ℝ => f q.1.1 q.1.2 q.2) :
    BuriedWeak.across B (fun yz => twoD l u t₀ t₁ (f yz)) =
      twoD l u t₀ t₁ (fun t x => BuriedWeak.across B (fun yz => f yz t x)) := by
  rw [twoD]
  unfold twoD
  rw [across_oriented B (f:=fun yz t => ∫ x in l.pos t..u.pos t, f yz t x)
      (time_integral l u (f:=f) hf) t₀ t₁]
  apply intervalIntegral.integral_congr
  intro t _
  exact across_oriented B (f:=fun yz x => f yz t x)
    (hf.comp ((continuous_fst.prodMk (continuous_const (y:=t))).prodMk continuous_snd)) _ _

variable {P} (hc : Continuous P.b) (hw : Global w) (i : I) (m : Kind)
    (φ : Test4) (t₀ t₁ : ℝ) (l u : Wall)
include hc hw

theorem slice_integrand :
    Continuous fun q : (Cross × ℝ) × ℝ =>
      integrand P.D c r (restrict φ q.1.1)
        (flow P.D P.b q.1.1.2 P.L P.hL i m w) q.1.2 q.2 :=
  bulk_cont hc hw continuous_fst.snd continuous_snd continuous_fst.fst.snd i m c r φ
    continuous_fst.fst.fst

theorem slice_inventory (t : ℝ) :
    Continuous fun q : Cross × ℝ =>
      (flow P.D P.b q.1.2 P.L P.hL i m w).U t (r*q.2) *
      (restrict φ q.1).val t (lab P.D c r t q.2) :=
  density_cont hc hw continuous_const (continuous_const.add (continuous_const.mul continuous_snd))
    (continuous_const.mul continuous_snd) continuous_fst i m φ

theorem section_continuous (t : ℝ) :
    Continuous fun yz : Cross => sectionAt P.D c r (restrict φ yz) l u
      (flow P.D P.b yz.2 P.L P.hL i m w) t :=
  parameter (f:=fun yz x => (flow P.D P.b yz.2 P.L P.hL i m w).U t (r*x) *
    (restrict φ yz).val t (lab P.D c r t x))
    (slice_inventory c r hc hw i m φ t) _ _

omit hw in
theorem slice_continuous : foldContinuous (slice P i m φ t₀ t₁) := by
  intro c r l u w hw
  have ht := twoD_cont l u (f:=fun yz : Cross =>
    integrand P.D c r (restrict φ yz) (flow P.D P.b yz.2 P.L P.hL i m w))
    (slice_integrand c r hc hw i m φ) t₀ t₁
  exact (ht.add (section_continuous c r hc hw i m φ l u t₀)).sub
    (section_continuous c r hc hw i m φ l u t₁)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.fold_congr
#print axioms Kasumi.BuriedWeak.across_strip
#print axioms Kasumi.BuriedWeak.slice_integrand
#print axioms Kasumi.BuriedWeak.slice_inventory
#print axioms Kasumi.BuriedWeak.section_continuous
#print axioms Kasumi.BuriedWeak.slice_continuous
