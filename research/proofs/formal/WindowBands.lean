import WindowTags

/-! A linear-size list of bands suffices after eliminating the unknown labels. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Fiber
variable {U V : List ℝ} {B : List Span} {l u : ℚ}
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y : ℝ}
variable {m n : ℕ} {I : Span}

def excludeBand (I v : Span) := constraint I (.omitOpen v.1 v.2)

def bands (P : Pol) (I : Span) (B : List Span) :=
  spanBand (trim I (table P B))::(stock P B).map (excludeBand I)

theorem bands_size (P : Pol) (I : Span) (B : List Span) :
    (bands P I B).length ≤ B.length+1 := by
  simpa only [bands,List.length_cons,List.length_map] using Nat.succ_le_succ (stock_size P B)

theorem quadratic {P : Pol} {b : Band} (hb : b∈bands P I B) : b.p.length ≤ 3 := by
  rcases List.mem_cons.mp hb with h|h
  · rw [h];simp [spanBand]
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
  exact degree _

theorem matches_all (hx : x∈interval I) (P : Pol) (B : List Span) :
    (∀ b∈bands P I B, Holds b x) ↔ ∀ r∈table P B, Obeys r x := by
  have he (v : Span) : Holds (excludeBand I v) x ↔ avoids x v :=
    encode_ok hx (.omitOpen v.1 v.2)
  simp only [bands,List.forall_mem_cons,List.forall_mem_map,span_holds,he,stock,prune_correct,
    box_holes,and_iff_right hx]

def collect (o : PressureScan.Data) (B : List Span) := bands (fixedPart o) (limitsQ o) B

theorem compatible (ha : Pinned o A x) (h : Sound B) (he : o.n=B.length)
    (hx : x∈interval (limitsQ o)) :
    (∀ b∈collect o B, Holds b x) ↔ Compatible A.points B :=
  (matches_all hx _ _).trans (table_pass ha h (ha.1.trans he))

end Kasumi.Window
#print axioms Kasumi.Window.bands_size
#print axioms Kasumi.Window.quadratic
#print axioms Kasumi.Window.matches_all
#print axioms Kasumi.Window.compatible
