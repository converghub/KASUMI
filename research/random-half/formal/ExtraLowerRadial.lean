import ExtraLowerPrice
import LargeLowerReceipt

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
open Band
variable {X Y d A U V t R e F : ℝ} {m k n : ℕ} {K : Kernel h w X Y d}
open Cert
variable {a b : Grid} {Q : ℕ}


namespace Seal

def mirroring (h w : ℕ) (a b : Grid) := every (fun y => every (fun x =>
  (a ((h-y)%h) x == a y x) && (b y ((w-x)%w) == b y x)) w) h

theorem neg_val {l : ℕ} [NeZero l] (x : Fin l) : (-x).val = (l-x.val)%l := by
  have hx : (l : Fin l) = 0 := by ext; simp
  rw [← Fin.val_natCast,Nat.cast_sub x.isLt.le,hx,Fin.cast_val_eq_self,zero_sub]

theorem mirror (ha : K.H.weight = Cert.value Q a) (hb : K.V.weight = Cert.value Q b)
    (ht : mirroring h w a b = true) : Mirror K.H.weight K.V.weight := by
  have hv (y : Fin h) (x : Fin w) :=
    show a ((h-y.val)%h) x.val = a y.val x.val ∧
        b y.val ((w-x.val)%w) = b y.val x.val from by
      simpa only [Bool.and_eq_true, beq_iff_eq] using
        test (test ht y.val y.isLt) x.val x.isLt
  refine ⟨?_,?_,K.oddH,K.oddV⟩
  · intro y x
    simp only [ha,Cert.value,neg_val,(hv y x).1]
  intro y x
  simp only [hb,Cert.value,neg_val,(hv y x).2]

theorem north (H V : Label h w → ℝ) (y : Fin h) (x : Fin w) (m : ℕ) :
    Track.value march (send H V) (y,x) (List.replicate m .N) =
      ∑ j ∈ range m, H (y+j,x) := by
  induction m generalizing y with
  | zero => simp [Track.value]
  | succ m ih =>
    rw [List.replicate_succ,Track.value,sum_range_succ']
    simp only [send,march,dy,dx,Int.cast_one,Int.cast_zero,add_zero,ih,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [add_assoc,add_comm (1:Fin h)]

theorem east (H V : Label h w → ℝ) (y : Fin h) (x : Fin w) (k : ℕ) :
    Track.value march (send H V) (y,x) (List.replicate k .E) =
      ∑ j ∈ range k, -V (y,x+j) := by
  induction k generalizing x with
  | zero => simp [Track.value]
  | succ k ih =>
    rw [List.replicate_succ,Track.value,sum_range_succ']
    simp only [send,march,dy,dx,Int.cast_one,Int.cast_zero,add_zero,ih,Nat.cast_zero,
      Nat.cast_add,Nat.cast_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [add_assoc,add_comm (1:Fin w)]

theorem face_sum (H V : Label h w → ℝ) (y : Fin h) (x : Fin w) (m k : ℕ) :
    face H V m k (y,x) =
      ((∑ j ∈ range m, (H (y+j,x) + H (y+j,x+k))) +
       (∑ j ∈ range k, (-V (y,x+j) + -V (y+m,x+j))))/(2*((m+k:ℕ):ℝ)) := by
  have hy : Track.finish march (y,x) (List.replicate m .N) = (y+m,x) := by
    simpa [elbow] using (elbow_end (y,x) m 0).1
  have hx : Track.finish march (y,x) (List.replicate k .E) = (y,x+k) := by
    simpa [elbow] using (elbow_end (y,x) 0 k).2
  simp only [face,chord,elbow,Track.value_append,hy,hx,east,north,
    sum_add_distrib,div_div]
  ring

end Seal

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Seal.mirror
#print axioms Kasumi.Grid.Extra.Seal.face_sum
