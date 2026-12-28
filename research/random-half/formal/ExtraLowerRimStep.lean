import ExtraLowerRim

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window
namespace Rim
variable {f g : Fin 128 → ℝ} {M : ℝ} {k r : ℕ}


def join (f : Fin 128 → ℝ) (k r : ℕ) :=
  flow Y f k r + link k r * ∑ i, f i

def raise (f : Fin 128 → ℝ) (y : ℕ) := join f (y/128) (y%128)

theorem continuous (f : Fin 128 → ℝ) (k : ℕ) : join f k 128 = join f (k+1) 0 := by
  unfold join flow
  rw [link_end,link_zero,prior_full]
  have hn : ((128:ℕ):Fin 128) = 0 := by decide
  rw [hn]
  simp [start,prior]
  ring

theorem zero (f : Fin 128 → ℝ) : raise f 0 = 0 := by
  simp [raise,join,flow,link_zero,prior,start,Y]

theorem last (f : Fin 128 → ℝ) : raise f 1024 = 0 := by
  norm_num [raise,join,flow,link,prior,start,Y]

theorem sub (f g : Fin 128 → ℝ) (y : ℕ) :
    raise (fun i => f i-g i) y = raise f y - raise g y := by
  simp only [raise,join,flow,prior,sum_sub_distrib]
  ring

theorem basic (hf : ∑ i, f i = 0) (y : ℕ) : raise f y = Window.lift Y f y := by
  simp [raise,join,hf,Window.lift]

theorem segment (hf : ∀ i, |f i| ≤ M) (t u : ℕ) :
    |∑ j ∈ range u, f ((t+j:ℕ):Fin 128)| ≤ u*M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range u) (fun j _ => hf ((t+j:ℕ):Fin 128))

theorem capped (hf : ∀ i, |f i| ≤ M) (y : ℕ) : |raise f y| ≤ M := by
  let k := y/128
  let r := y%128
  have hr : r ≤ 128 := (Nat.mod_lt _ (by decide : 0 < 128)).le
  have hx : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have hp : |prior f r| ≤ r*M := by simpa [prior] using segment hf 0 r
  have hq : |(∑ i, f i)-prior f r| ≤ (128-(r:ℝ))*M := by
    have h1 := sum_range_add (fun i : ℕ => f i) r (128-r)
    rw [Nat.add_sub_of_le hr] at h1
    rw [← prior_full,prior,prior,h1,add_sub_cancel_left]
    simpa only [Nat.cast_sub hr,Nat.cast_ofNat] using segment hf r (128-r)
  have he : raise f y = start Y 128 k r*f r +
      (Y k-Y (k+1)+link k r)*prior f r + link k r*((∑ i, f i)-prior f r) := by
    unfold raise join flow k r
    ring
  have hn := start_nonneg (k:=k) pos hr
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hn]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hf _) hn)
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left hq (abs_nonneg _))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (stable k r hr) hx]

theorem step (f : Fin 128 → ℝ) (y : ℕ) :
    raise f (y+1)-raise f y =
      Window.point Y 128 y*(f ((y:Fin 128)+1)-f y) +
        (link (y/128) (y%128+1)-link (y/128) (y%128))*∑ i, f i := by
  have hx : ((y%128:ℕ) : Fin 128) = y := by ext; simp
  unfold raise Window.point
  rw [cycle 128 _ (continuous f)]
  unfold join flow start prior
  rw [sum_range_succ]
  push_cast
  rw [hx]
  ring

theorem variation (hf : ∀ i, |f i| ≤ M) (y : ℕ) :
    |raise f (y+1)-raise f y-Window.point Y 128 y*(f ((y:Fin 128)+1)-f y)| ≤ slope y*M := by
  have hs : |∑ i, f i| ≤ (128:ℕ)*M := by
    simpa only [card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul] using
      (abs_sum_le_sum_abs f univ).trans (sum_le_sum fun i _ => hf i)
  rw [step,add_sub_cancel_left,abs_mul,slope]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_eq (by ring)

end Rim

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Rim.capped
#print axioms Kasumi.Grid.Extra.Rim.variation
