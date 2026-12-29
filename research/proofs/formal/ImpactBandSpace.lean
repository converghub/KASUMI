import ImpactBandSample

/-! Spatial error from actual initial and final momentum measurements.
The axial kinetic sum uses only cell masses and first moments. The
transverse second moments and the complement of the band are retained. -/
noncomputable section
namespace Kasumi.Impact.Hybrid
open Coarse Film Set MeasureTheory

def kinetic (F : Frame) (a b : ℝ) :=
  massCell F (slab a b) * mean F (slab a b) 0 ^ 2 / 2

def missing (F : Frame) (l x r H f : ℝ) :=
  let a := x - H*f
  let b := x + H*(1-f)
  (∫ p, second F 0 p ∂slab l r) / 2 -
    (kinetic F l a + kinetic F a b + kinetic F b r)

def Fits (l x r H : ℝ) := 0 ≤ H ∧ H ≤ x-l ∧ H ≤ r-x

theorem missing_eq {F : Frame} {D : Coarse.Front} {l x r H f : ℝ}
    (hm : Moments F (slab l r)) (hc : Cut F (slab l r) 0 D (Plane x))
    (h : Fits l x r H) (hf : f ∈ Icc (0:ℝ) 1) :
    missing F l x r H f = jumpCost D (H*f) (H*(1-f)) := by
  obtain ⟨hu,hv,hs⟩ := part h.1 hf
  let a := x-H*f
  let b := x+H*(1-f)
  have hl : l ≤ a := by dsimp [a]; linarith only [hv,hs,h.2.1]
  have ha : a ≤ x := sub_le_self _ hu
  have hb : x ≤ b := le_add_of_nonneg_right hv
  have hr : b ≤ r := by dsimp [b]; linarith only [hu,hs,h.2.2]
  have hp := (three_partition hl ha hb hr).1
  have he := actual_split hm hc hl ha hb hr
  rw [show x-a = H*f by unfold a; ring,show b-x = H*(1-f) by unfold b; ring] at he
  have hz (i : Fin 3) := variance_formula (moments_piece hm hp i) 0
  have hi := partition_integral hp (hm.square 0)
  simp only [hz] at he
  rw [Fin.sum_univ_three] at hi he
  rw [←he,missing,hi]
  change (_ + _ + _) / 2 - (kinetic F l a + kinetic F a b + kinetic F b r) = _
  simp only [show three l a b r 0 = slab l a by rfl,show three l a b r 1 = slab a b by rfl,
    show three l a b r 2 = slab b r by rfl,kinetic]
  ring

variable (d : Setup) {S : Stack} (w : Window S)

def frontStart := S.gas.s*w.start
def frontEnd := solidTip S w.finish
def baseEnd := solidEdge S w.finish
def initialSpace := min (frontStart w-w.left) (0-frontStart w)
def finalSpace := min (frontEnd w-baseEnd w) (w.right-frontEnd w)
def initialLoss (H f : ℝ) :=
  four fun b i => missing (stateAt d w b i w.start) w.left (frontStart w) 0 H f
def finalLoss (H f : ℝ) :=
  four fun b i => missing (stateAt d w b i w.finish) (baseEnd w) (frontEnd w) w.right H f

variable {H f : ℝ}

theorem initial_loss (h : S.Oriented) (hh : H ∈ Icc 0 (initialSpace w))
    (hf : f ∈ Icc (0:ℝ) 1) :
    initialLoss d w H f = loss (compressionFront S.gas) H f := by
  have e (b i : Bool) :=
    let ha := gas_layer d w b i h ⟨le_rfl,w.early.le⟩
    missing_eq ha.moments ha.cut ⟨hh.1,le_min_iff.mp hh.2⟩ hf
  simp only [initialLoss,frontStart,four,both,e,loss]
  ring

theorem final_loss (h : S.Oriented) (hh : H ∈ Icc 0 (finalSpace w))
    (hf : f ∈ Icc (0:ℝ) 1) :
    finalLoss d w H f = loss (plateFront S h) H f := by
  have e (b i : Bool) :=
    let ha := plate_layer d w b i h w.late le_rfl
    missing_eq ha.moments ha.cut ⟨hh.1,le_min_iff.mp hh.2⟩ hf
  simp only [finalLoss,baseEnd,frontEnd,four,both,e,loss]
  ring

end Kasumi.Impact.Hybrid
#print axioms Kasumi.Impact.Hybrid.missing_eq
#print axioms Kasumi.Impact.Hybrid.initial_loss
#print axioms Kasumi.Impact.Hybrid.final_loss
