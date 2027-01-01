import release_root
import release_cert

/-! Exact verification of the three 24-place root enclosures. The sign
at the upper endpoint of the last interval is particularly small. All
square-root bounds are verified by rational squaring before comparison. -/
noncomputable section
namespace Kasumi.Release
open Set

theorem decimal_test {b : Branch} {l r : ℝ}
    (hl : l ∈ Icc 0.978 0.982) (hr : r ∈ Icc 0.978 0.982)
    (hp : 0 < mismatch b.val l) (hn : mismatch b.val r < 0) :
    root b ∈ Icc l r := by
  have h := mismatch_falls (zone b)
  constructor
  · exact le_of_not_gt fun e => (not_lt_of_ge hp.le)
      ((h (bracket b) hl e).trans_eq (matched b))
  · exact le_of_not_gt fun e => (not_lt_of_ge hn.le)
      ((matched b).symm.trans_lt (h hr (bracket b) e))

theorem direct_decimal : root direct ∈
    Icc 0.980262730730440101692344 0.980262730730440101692345 := by
  apply decimal_test (by norm_num) (by norm_num)
  · have hd : D 0.980262730730440101692344 ∈
        Icc 0.0641235535302090491400127086 0.0641235535302090491400127087 := by
      apply jump_enclosure (l := 0.915188933325760336986312080910) (r := 0.915188933325760336986312080911) <;>
        norm_num [P]
    have hs : S x 0.980262730730440101692344 ≤ 2.0119831457622991556298496343 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [x]⟩
    change 0 < mismatch x 0.980262730730440101692344
    unfold mismatch U
    unfold x at *
    linarith only [hs,hd.1]
  · have hd : D 0.980262730730440101692345 ∈
        Icc 0.0641235535302090491400097137 0.0641235535302090491400097138 := by
      apply jump_enclosure (l := 0.915188933325760336986315781067) (r := 0.915188933325760336986315781068) <;>
        norm_num [P]
    have hs : 2.0119831457622991556298502790 ≤ S x 0.980262730730440101692345 :=
      Real.le_sqrt_of_sq_le (by norm_num [x])
    change mismatch x 0.980262730730440101692345 < 0
    unfold mismatch U
    unfold x at *
    linarith only [hs,hd.2]

theorem first_decimal : root (split 0.6 (by norm_num)) ∈
    Icc 0.980250832785889311444795 0.980250832785889311444796 := by
  have ha : S x 0.6 ∈ Icc 2.0749638852163045685711568575 2.0749638852163045685711568576 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num [x]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [x]⟩⟩
  apply decimal_test (by norm_num) (by norm_num)
  · have hd : D 0.980250832785889311444795 ∈
        Icc 0.0641591851775961832181231948 0.0641591851775961832181231949 := by
      apply jump_enclosure (l := 0.915144912692022138533721116033) (r := 0.915144912692022138533721116034) <;>
        norm_num [P]
    have hs : S 0.6 0.980250832785889311444795 ≤ 2.0253901624682521891617520666 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    change 0 < mismatch 0.6 0.980250832785889311444795
    unfold mismatch U
    unfold x at *
    linarith only [ha.1,hs,hd.1]
  · have hd : D 0.980250832785889311444796 ∈
        Icc 0.0641591851775961832181202001 0.0641591851775961832181202002 := by
      apply jump_enclosure (l := 0.915144912692022138533724815579) (r := 0.915144912692022138533724815580) <;>
        norm_num [P]
    have hs : 2.0253901624682521891617525370 ≤ S 0.6 0.980250832785889311444796 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    change mismatch 0.6 0.980250832785889311444796 < 0
    unfold mismatch U
    unfold x at *
    linarith only [ha.2,hs,hd.2]

theorem last_decimal : root (split 0.601 (by norm_num)) ∈
    Icc 0.980251485501419408406962 0.980251485501419408406963 := by
  have ha : S x 0.601 ∈ Icc 2.0735108329481461623612320646 2.0735108329481461623612320647 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num [x]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [x]⟩⟩
  apply decimal_test (by norm_num) (by norm_num)
  · have hd : D 0.980251485501419408406962 ∈
        Icc 0.0641572305263840733416612551 0.0641572305263840733416612552 := by
      apply jump_enclosure (l := 0.915147327454244271313011042779) (r := 0.915147327454244271313011042780) <;>
        norm_num [P]
    have hs : S 0.601 0.980251485501419408406962 ≤ 2.0249481299036688724293637879 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    change 0 < mismatch 0.601 0.980251485501419408406962
    unfold mismatch U
    unfold x at *
    linarith only [ha.1,hs,hd.1]
  · have hd : D 0.980251485501419408406963 ∈
        Icc 0.0641572305263840733416582605 0.0641572305263840733416582606 := by
      apply jump_enclosure (l := 0.915147327454244271313014742359) (r := 0.915147327454244271313014742360) <;>
        norm_num [P]
    have hs : 2.0249481299036688724293642608 ≤ S 0.601 0.980251485501419408406963 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    change mismatch 0.601 0.980251485501419408406963 < 0
    unfold mismatch U
    unfold x at *
    linarith only [ha.2,hs,hd.2]

end Kasumi.Release
end
#print axioms Kasumi.Release.decimal_test
#print axioms Kasumi.Release.direct_decimal
#print axioms Kasumi.Release.first_decimal
#print axioms Kasumi.Release.last_decimal
