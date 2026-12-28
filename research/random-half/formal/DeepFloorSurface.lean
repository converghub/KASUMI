import DeepFloorMarine
import DeepFloorMarkers

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}
variable (K : Fleet D d) (A : Finset Place) (J : Adjusted K A Q)
variable (v : D.Valid Q) (S : ∀ j, Survey (K j).H (D.guide j) D.n e)
  (hb : ∀ j, (K j).H.invoice A < 1)
  (hs : ∀ j, Markers.cost (S j) A < 1)
  (hz : |drift 128 80 A.card| ≤ D.z)


include S hb hs in
theorem fee_le (j : Bool) (y x : ℕ) :
    |(D.X j).offset (row K A j y) x| ≤
      (D.X j).expense (D.guide j) (D.rawH j) D.n x := by
  refine Train.offset_le _ _ _ _ _ ((K j).row A _) ?_ _
  exact fun i _ r hr => Markers.anchor (S j) A (hs j) (hb j) y ((K j).row A _) i r hr

include v hb hs in
theorem along (j : Bool) (y x : ℕ) (hx : x ≤ 512) :
    |currentH K A J j y x + liftY y * ratio D A * ((D.X j).edge x * Q j)| ≤
      liftY y * (((D.X j).edge x * D.R j +
        (D.X j).expense (D.guide j) (D.rawH j) D.n x) + (D.X j).edge x * Q j) +
        Rim.slope y * ((D.X j).edge x * D.M j) := by
  let f := fun i : Fin 128 => (J j).ψ (i,x)
  let u := (D.X j).edge x
  let h := bias ((K j).H.atEdge A) (ratio D A*Q j)
  have hu : 0 ≤ u := (v.scan _ hx).gain j
  have hf : ∀ i, |f i| ≤ D.M j := fun i => Bridge.edge (J j) (i,x)
  have he : currentH K A J j y x + liftY y * ratio D A * ((D.X j).edge x * Q j) =
      liftY y * (u*(h (y,x)+(f ((y:Fin 128)+1)-f y)) - (D.X j).offset (row K A j y) x) +
        u*(Rim.raise f (y+1)-Rim.raise f y-liftY y*(f ((y:Fin 128)+1)-f y)) := by
    unfold currentH Train.current arc h u f row bias
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (ypos y),abs_of_nonneg hu]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (ypos y)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hu]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((J j).hor y x) hu)
      (fee_le K A S hb hs j y x)).trans_eq (by unfold u; ring)
  exact (mul_le_mul_of_nonneg_left (Rim.variation hf y) hu).trans_eq (by unfold u; ring)

include v in
theorem across (j : Bool) (y x : ℕ) (hx : x < 512) :
    |currentV K A J j y x| ≤
      (D.X j).edge (x+1)*D.T j + |(D.X j).change x| * D.M j := by
  let f := fun i : Fin 128 => (J j).ψ (i,x)
  let g := fun i : Fin 128 => (J j).ψ (i,(x:Fin 80)+1)
  let c := col K A j x
  let u := (D.X j).edge (x+1)
  have hu : 0 ≤ u := (v.scan (x+1) hx).gain j
  have hf : ∀ i, |f i| ≤ D.M j := fun i => Bridge.edge (J j) (i,x)
  have ht : ∀ i, |c i-(g i-f i)| ≤ D.T j := fun i => (J j).ver i x
  have he : currentV K A J j y x =
      u * Rim.raise (fun i => c i - (g i-f i)) y - (D.X j).change x*Rim.raise f y := by
    unfold currentV arc
    rw [Rim.sub,Rim.sub,Rim.basic (f:=c) ((K j).col A x),← Train.step]
    unfold u c g f
    rw [Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hu]
  exact add_le_add (mul_le_mul_of_nonneg_left (Rim.capped ht y) hu)
    (mul_le_mul_of_nonneg_left (Rim.capped hf y) (abs_nonneg _))

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.along
#print axioms Kasumi.Grid.Deep.Tide.across
