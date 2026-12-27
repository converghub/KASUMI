import CaseForceCubeCode

/-! Verify both directions of every incidence list before using it for
linear-size residual checks. The results imply the dense graph tests. -/
namespace Kasumi.CaseForce.Cube

abbrev Fans := Cell → List Edge
def testFans (side : Edge → Cell) (fans : Fans) : Bool :=
  (every fun i => decide (fans i).Nodup && (fans i).all fun e => decide (side e = i)) &&
  (every fun e => decide (e ∈ fans (side e)))

def gather (fans : Fans) (x : Edge → ℤ) (i : Cell) := ((fans i).map x).sum
def sparse (pos neg : Fans) (x : Edge → ℤ) (i : Cell) :=
  gather pos x i - gather neg x i

theorem gather_eq {side : Edge → Cell} {fans : Fans} (h : testFans side fans = true)
    (x : Edge → ℤ) (i : Cell) :
    gather fans x i = ∑ e, if side e = i then x e else 0 := by
  simp only [testFans,Bool.and_eq_true,every_eq,List.all_eq_true,decide_eq_true_eq] at h
  have he : (fans i).toFinset = Finset.univ.filter fun e => side e = i := by
    ext e
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨(h.1 i).2 e,fun hi => hi ▸ h.2 e⟩
  rw [gather,← List.sum_toFinset x (h.1 i).1,he,Finset.sum_filter]

variable (c : Input Cell Edge) {pos neg : Fans}

theorem sparse_eq (hp : testFans c.inc.dst pos = true) (hn : testFans c.inc.src neg = true)
    (x : Edge → ℤ) (i : Cell) : sparse pos neg x i = netAt c x i := by
  rw [sparse,gather_eq hp,gather_eq hn,netAt,total_eq,Finset.sum_sub_distrib]

def testPrimal (p n : Fans) :=
  every fun i => decide (sparse p n c.h i = sparse p n (pred c) i - c.b i)

def testDual (p n : Fans) :=
  every fun i => decide (sparse p n c.m i = sparse p n (loadL c) i)

theorem sparse_primal (hp : testFans c.inc.dst pos = true) (hn : testFans c.inc.src neg = true)
    (h : testPrimal c pos neg = true) : testFlow c = true := by
  simpa only [testPrimal,testFlow,sparse_eq c hp hn] using h

theorem sparse_dual (hp : testFans c.inc.dst pos = true) (hn : testFans c.inc.src neg = true)
    (h : testDual c pos neg = true) : testLoad c = true := by
  simpa only [testDual,testLoad,sparse_eq c hp hn] using h

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.gather_eq
#print axioms Kasumi.CaseForce.Cube.sparse_eq
#print axioms Kasumi.CaseForce.Cube.sparse_primal
#print axioms Kasumi.CaseForce.Cube.sparse_dual
