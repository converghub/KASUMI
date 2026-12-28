import DeepFloorTrains

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band


namespace Markers
variable {R d e : ℝ} {H : Wave 128 80 R d} {G : Guide} {n : ℕ}
  (S : Survey H G n e) (A : Finset Place)

/-- Five possible phase origins. Different ramps may share an origin. -/
def initial (a : Fin 5) := (↑(startAt a.val) : Fin 80)

def pair (j : Fin n) (y : Fin 128) (a : Fin 5) :=
  S.checkAt A j y (initial a) + S.checkAt A j y (initial a + (↑(80-G.length j.val:ℕ):Fin 80))

def cost := ∑ j : Fin n, ∑ y : Fin 128, ∑ a : Fin 5, pair S A j y a

theorem nonneg (j : Fin n) (y : Fin 128) (a : Fin 5) : 0 ≤ pair S A j y a :=
  add_nonneg (S.at_nonneg ..) (S.at_nonneg ..)

theorem pos : 0 ≤ cost S A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg ..

theorem moment (p : ℕ) : mass univ p (cost S) ≤
    (Fintype.card Place).choose p * ((n:ℝ)*128*5*4*exp (-e)) := by
  have h (j : Fin n) (y : Fin 128) (x : Fin 80) :
      mass univ p (fun A => S.checkAt A j y x) ≤
        (Fintype.card Place).choose p * (2*exp (-e)) :=
    ((S.meter j).perm (Equiv.subLeft (y,x))).budget p
  have he (j : Fin n) (y : Fin 128) (a : Fin 5) :
      mass univ p (fun A => pair S A j y a) ≤
        (Fintype.card Place).choose p * (4*exp (-e)) := by
    rw [mass]
    unfold pair
    rw [sum_add_distrib]
    exact (add_le_add (h j y _) (h j y _)).trans_eq (by ring)
  have hh := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun y _ =>
    sum_le_sum (s:=univ) fun a _ => he j y a
  unfold mass cost
  rw [sum_comm]
  simp only [mass,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  refine le_trans ?_ (hh.trans_eq (by push_cast; ring))
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [sum_comm]

theorem small (hh : cost S A < 1) (j : Fin n) (y : Fin 128) (i : ℕ) :
    S.checkAt A j y (↑(startAt i):Fin 80) < 1 ∧
    S.checkAt A j y ((↑(startAt i):Fin 80)+(↑(80-G.length j.val:ℕ):Fin 80)) < 1 := by
  let a : Fin 5 := i
  have hi : initial a = (↑(startAt i):Fin 80) := by
    ext
    simp only [initial,a,startAt,Fin.val_natCast]
    omega
  have hb : pair S A j y a < 1 := by
    apply lt_of_le_of_lt _ hh
    apply le_trans _ (single_le_sum (f:=fun j => ∑ y, ∑ a, pair S A j y a)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg ..) (mem_univ j))
    apply le_trans _ (single_le_sum (f:=fun y => ∑ a, pair S A j y a)
      (fun _ _ => sum_nonneg fun _ _ => nonneg ..) (mem_univ y))
    exact single_le_sum (f:=fun a => pair S A j y a) (fun _ _ => nonneg ..) (mem_univ a)
  rw [pair,hi] at hb
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (S.at_nonneg ..)) hb,
    lt_of_le_of_lt (le_add_of_nonneg_left (S.at_nonneg ..)) hb⟩

theorem anchor (hs : cost S A < 1) (hb : H.invoice A < 1) (y : Fin 128)
    (hf : ∑ x, H.atEdge A (y,x) = 0) (i r : ℕ) (hr : r ≤ 80) :
    |prior (shifted (fun x => H.atEdge A (y,x)) (startAt i)) r| ≤ G.budget R 80 r n := by
  let f := fun x => H.atEdge A (y,x)
  have he := (shift_sum f (startAt i)).trans hf
  refine anchored _ he (fun _ => H.small A hb _) ?_ r hr
  intro j hj
  let t : Fin n := ⟨j,hj⟩
  have ht (x : Fin 80) (hx : S.checkAt A t y x < 1) :
      |∑ u ∈ range (G.length j), H.atEdge A (y,x+u)| ≤ G.toll j := by
    rw [← H.arc_at]
    exact ((S.meter t).perm (Equiv.subLeft (y,x))).small A hx
  obtain ⟨hl,hq⟩ := small S A hs t y i
  rw [suffix _ he (S.length j hj)]
  exact ⟨ht _ hl,by simpa only [shifted,f,add_assoc] using ht _ hq⟩
end Markers

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Markers.moment
#print axioms Kasumi.Grid.Deep.Tide.Markers.anchor
