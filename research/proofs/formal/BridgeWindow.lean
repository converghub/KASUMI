import BridgeTest
import BridgeFront

/-! A single field across the shock. The section at zero belongs to the
upstream side. In particular there is no double counting at that face. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set MeasureTheory

theorem slab_integrable {B : Slab} {s : Stream} {A c : ℝ} (V : ℝ) (i : D)
    (m : Component) (φ : Weight) (l r : ℝ)
    (ht : ∀ t ∈ Icc 0 B.T, Bracket s.T A (d t) (slip c t)) :
    Integrable (kernel V A i m (layer s V A (slip c)) φ) (box B l r) := by
  obtain ⟨R,h⟩ := chart s V A c i m
  let H := derivFlux (transport V i m (layer s V A (slip c))) R φ
  have hi (b : Slot) : Integrable (H b) (box B l r) :=
    box_integrable _ _ _ _ fun p hp =>
      ((weighted_column φ (h p (ht _ hp.1.1)).1).rate b).continuousWithinAt
  refine ((hi none).add (((hi (some 0)).add (hi (some 1))).add (hi (some 2)))).congr ?_
  refine (ae_box B l r).mono ?_
  intro p hp
  calc
    _ = ∑ b, H b p := by simp only [Pi.add_apply,Fintype.sum_option,Fin.sum_univ_three]
    _ = _ := by
      simp only [H,kernel,derivFlux,Finset.sum_add_distrib,← Finset.sum_mul,(h p (ht _ hp.1.1)).2]

theorem split_box (B : Slab) {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r) :
    box B l r = box B l 0 + box B 0 r := by
  have h : volume.restrict (Ioc l r) =
      volume.restrict (Ioc l 0) + volume.restrict (Ioc 0 r) := by
    rw [← Ioc_union_Ioc_eq_Ioc hl hr,
      Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  unfold box rect
  rw [h,Measure.prod_add,Measure.add_prod]

theorem ae_open (B : Slab) (l r : ℝ) : ∀ᵐ p ∂box B l r, p.1.2 ∈ Ioc l r := by
  unfold box rect
  rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
  exact (ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod
    (measurableSet_Ioc.prod measurableSet_Ioc))).mono (fun _ h => h.1.2)

def vanishes (B : Slab) (l r : ℝ) (φ : Weight) :=
  (∀ p, rim B p → φ.val p = 0) ∧ (∀ p, p.1.2 = l → φ.val p = 0) ∧
    (∀ p, p.1.2 = r → φ.val p = 0)

theorem face_zero {a : ℝ} {φ : Weight} (B : Slab) (V : ℝ) (i : D)
    (m : Component) (u : Field) (h : ∀ p : Point, p.1.2 = a → φ.val p = 0) :
    face B (normalTest V i m u φ) a = 0 := by
  have hz (t : ℝ) (yz : Plane) : φ.val ((t,a),yz) = 0 := h _ rfl
  simp [face,normalTest,flux,hz]

variable {N : ℝ} (hN : 1 < N) (V : ℝ)

def joined (c : ℝ) : Field :=
  fun t x => if x 0 ≤ V*t then left hN V c t x else right hN V c t x

theorem on_side (c : ℝ) (i : D) (m : Component) (φ : Weight) (p : Point) :
    kernel V (scale hN) i m (joined hN V c) φ p =
      if p.1.2 ≤ 0 then kernel V (scale hN) i m (left hN V c) φ p
      else kernel V (scale hN) i m (right hN V c) φ p := by
  have he : point V p 0 ≤ V*p.1.1 ↔ p.1.2 ≤ 0 := by simp [point]
  split <;> rename_i h <;> simp only [kernel,transport,joined,he,h,if_true,if_false]

def WeakWindow (u : Field) : Prop :=
  ∀ B : Slab, B.T ≤ duration (scale hN) → ∀ l r : ℝ, l ≤ 0 → 0 ≤ r →
    ∀ φ : Weight, vanishes B l r φ → ∀ i m,
    (∫ p, kernel V (scale hN) i m u φ p ∂box B l r) +
      face B (fun p => jumpTerm hN V i m p * φ.val p) 0 = 0

theorem weak {c : ℝ} (hc : c ≤ 1) : WeakWindow hN V (joined hN V c) := by
  intro B hT l r hl hr φ hz i m
  have ht (t : ℝ) (h : t ∈ Icc 0 B.T) := both hN hc h.1 (h.2.trans hT)
  obtain ⟨a,ha⟩ := slab_balance V i m φ hl (fun t h => (ht t h).1) hz.1
  obtain ⟨b,hb⟩ := slab_balance V i m φ hr (fun t h => (ht t h).2) hz.1
  let K := kernel V (scale hN) i m (joined hN V c) φ
  have e : K =ᵐ[box B l 0] kernel V (scale hN) i m (left hN V c) φ :=
    (ae_open B l 0).mono fun p h => (on_side hN V c i m φ p).trans (if_pos h.2)
  have f : K =ᵐ[box B 0 r] kernel V (scale hN) i m (right hN V c) φ :=
    (ae_open B 0 r).mono fun p h => (on_side hN V c i m φ p).trans (if_neg (not_le.mpr h.1))
  have u := (slab_integrable V i m φ l 0 (fun t h => (ht t h).1)).congr e.symm
  have v := (slab_integrable V i m φ 0 r (fun t h => (ht t h).2)).congr f.symm
  have hj : face B (fun p => jumpTerm hN V i m p * φ.val p) 0 =
      face B (normalTest V i m (right hN V c) φ) 0 -
      face B (normalTest V i m (left hN V c) φ) 0 := by
    refine Eq.trans ?_ (face_sub (hb 0) (ha 0))
    have eq (t : ℝ) (yz : Plane) := moving_jump hN V c i m ((t,0),yz) rfl
    simp only [face,normalTest,flux,← eq,sub_mul,left,right]
  change (∫ p, K p ∂box B l r) + _ = _
  rw [split_box B hl hr,integral_add_measure u v,integral_congr_ae e,integral_congr_ae f,hj]
  unfold left right
  rw [a,b,face_zero B V i m _ hz.2.1,face_zero B V i m _ hz.2.2]
  ring

end Kasumi.Bridge
#print axioms Kasumi.Bridge.slab_integrable
#print axioms Kasumi.Bridge.split_box
#print axioms Kasumi.Bridge.ae_open
#print axioms Kasumi.Bridge.face_zero
#print axioms Kasumi.Bridge.on_side
#print axioms Kasumi.Bridge.weak
