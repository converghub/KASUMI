import ImpactStreamStrip

/-! The slip source splits equally between the constituents. The
dilating region carries no slip source even though it contains drag. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
  (j : Channel) {φ : Bool → Scalar} (h : S.Oriented)
  (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ)

include h hp hc in
theorem final_jump (hn : Release.Expanding S) :
    Film.inner S.arrive w.finish j (φ true) true (Release.after d w true i) -
      Film.inner S.arrive w.finish j (φ false) false (Release.after d w false i) =
      j.weight * ((slipLoss d S.arrive w.finish φ (Release.upstream w) +
        slipLoss d S.arrive w.finish φ (Release.downstream w))/2) := by
  have e : Film.inner S.arrive w.finish j (φ false) false (Release.cell d S false i) =
      Film.inner S.arrive w.finish j (φ true) true (Release.cell d S true i) :=
    lip_side_eq _ _ hc (Release.transverse d S.water.post S.water.v S.depth S.arrive i j)
  have p := inner_jump (Release.before_valid d w hn) i j hp hc
  have q := inner_jump (Release.ahead_valid d w h) i j hp hc
  simp only [Release.after,Film.inner,Row.volume,slipLoss] at e p q ⊢
  linear_combination p + q - e

def signedSeam (φ : Bool → Scalar) :=
  sign b * rowSum d w b i (fun a e R => Film.inner a e j (φ b) b R)

include h hp hc in
theorem stream_seam :
    signedSeam d w false i j φ + signedSeam d w true i j φ = j.weight * (slip d w φ/2) := by
  have p := inner_jump (waiting_valid d w) i j hp hc
  have q := inner_jump (crossing_valid d w) i j hp hc
  simp only [signedSeam,rowSum,sign,Bool.false_eq_true,if_false,if_true,lastRow,slip]
  split
  · rename_i hn
    have r := final_jump d w i j h hp hc hn
    simp only [Release.throughout,Release.early,slipLoss] at r ⊢
    linear_combination p + q + r
  rename_i hn
  have r := inner_jump (coupled_valid d w h (le_of_not_gt hn)) i j hp hc
  simp only [timeline,slipLoss]
  linear_combination p + q + r

theorem outside_zero (hs : OuterZero w φ) :
    rowSum d w b i (fun a e R => exterior a e j (φ b) b R) = 0 := by
  obtain ⟨l,r,l',r',_⟩ := sheet_ends d w b i
  obtain ⟨u,v⟩ := last_ends d w b i
  rw [rowSum,exterior_zero w j hs b _ _ _ l r,exterior_zero w j hs b _ _ _ l' r',
    exterior_zero w j hs b _ _ _ u v,add_zero,add_zero]

def stripFront (ψ : Scalar) := rowSum d w b i (fun a e R => frontSource a e ψ R)

include h hp in
theorem strip_zero (hs : OuterZero w φ) :
    (∫ z in w.box, Wedge.work (φ b) (streamFlux d w b i j) z) +
    (∫ z in w.box, streamBulk d w b i j (φ b) z) +
    j.weight * stripFront d w b i (φ b) + signedSeam d w b i j φ = 0 := by
  have e := strip_closure d w b i j (hp b) h
  rw [outside_zero d w b i j hs,
    Row.end_zero _ _ (t := w.start) (fun z hz => hs b z (.inl hz)),
    Row.end_zero _ _ (t := w.finish) (fun z hz => hs b z (.inr (.inl hz))),
    sub_zero,add_zero] at e
  rw [(stream_work d w b i j h (hp b)).2,(stream_body d w b i j h (hp b)).2]
  simp only [stripFront,signedSeam,rowSum,stripEquation] at e ⊢
  linear_combination e

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.final_jump
#print axioms Kasumi.Impact.Solution.stream_seam
#print axioms Kasumi.Impact.Solution.outside_zero
#print axioms Kasumi.Impact.Solution.strip_zero
