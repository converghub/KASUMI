import WallLedgerRoutes
import WallLedgerScalars

/-! Integer balances exist without a connectedness assumption. A quotient
selects a shared anchor for each equivalence class of routable vertices.
Isolated vertices only need a zero column. -/

noncomputable section
namespace Kasumi.WallLedger

variable {V E : Type*} [Fintype E] [DecidableEq V] (m : Incidence V E)

def connected (x y : V) :=
  ∃ p : E → ℤ, ∀ i, netZ m p i = (if y=i then 1 else 0) - (if x=i then 1 else 0)

theorem refl_path (i : V) : connected m i i := by
  refine ⟨0,?_⟩
  simp [netZ]

theorem flip_path {i j : V} (h : connected m i j) : connected m j i := by
  obtain ⟨p,hp⟩ := h
  refine ⟨0-p,fun k => ?_⟩
  rw [netZ_sub,hp]
  have hz : netZ m 0 k = 0 := by simp [netZ]
  rw [hz]
  abel

theorem join_path {i j k : V} (h : connected m i j) (g : connected m j k) : connected m i k := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  refine ⟨p+q,fun l => ?_⟩
  rw [netZ_add,hp,hq]
  abel

def components : Setoid V :=
  ⟨connected m,⟨refl_path m,flip_path m,join_path m⟩⟩

def anchor (i : V) : V := (Quotient.mk (components m) i).out

theorem anchor_path (i : V) : connected m (anchor m i) i := by
  exact @Quotient.exact V (components m) _ _ (Quotient.out_eq (Quotient.mk (components m) i))

theorem agree_edge (f : E) : anchor m (m.dst f) = anchor m (m.src f) := by
  classical
  have hp : connected m (m.src f) (m.dst f) := ⟨_,edge_path m f⟩
  have he : Quotient.mk (components m) (m.src f) = Quotient.mk (components m) (m.dst f) :=
    Quotient.sound hp
  exact congrArg Quotient.out he.symm

theorem integer_paths : ∃ paths, Paths m (anchor m) paths := by
  choose p hp using anchor_path m
  exact ⟨p,agree_edge m,hp⟩

def rooted (paths : V → E → ℤ) (u v : E → ℤ) (p t : V → ℤ) : Trace V E :=
  ⟨u,v,p,t,route m paths (step m u p),
    route m paths (step m (twiceMinus u v) (twiceMinus p t))⟩

theorem rooted_checked {paths : V → E → ℤ} {root : V → V}
    (hp : Paths m root paths) (u v : E → ℤ) (p t : V → ℤ) :
    Checked m (rooted m paths u v p t) :=
  ⟨route_accept m hp _ _,route_accept m hp _ _⟩

theorem always_routable :
    ∃ paths, ∀ u v p t, Checked m (rooted m paths u v p t) := by
  obtain ⟨paths,hp⟩ := integer_paths m
  exact ⟨paths,rooted_checked m hp⟩

omit [DecidableEq V] [Fintype E] in
theorem step_polar (u v : E → ℤ) (p t : V → ℤ) :
    step m (twiceMinus u v) (twiceMinus p t) = twiceMinus (step m u p) (step m v t) := by
  funext e
  simp only [twiceMinus,step]
  abel

omit [DecidableEq V] in
theorem dual_k (paths : V → E → ℤ) (u v : E → ℤ) (p t : V → ℤ) :
    (rooted m paths u v p t).k =
      twiceMinus (route m paths (step m u p)) (route m paths (step m v t)) := by
  rw [rooted,step_polar]
  funext e
  simp only [route,twiceMinus,add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

def single (u v : E → ℤ) (p : V → ℤ) (h : E → ℤ) : Trace V E :=
  let c := step m u p
  ⟨u,v,p,0,h,(v-c)+(v-c)+h⟩

theorem single_checked {u h : E → ℤ} {p : V → ℤ} (hc : Accept m u p h) (v : E → ℤ) :
    Checked m (single m u v p h) := by
  refine ⟨hc,fun i => ?_⟩
  dsimp only [single]
  rw [step_polar,show step m v 0 = v by funext e;simp [step]]
  change _ = netZ m (v+v-step m u p) i
  rw [netZ_add,netZ_add,netZ_sub,hc i,netZ_sub,netZ_add]
  abel

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.refl_path
#print axioms Kasumi.WallLedger.flip_path
#print axioms Kasumi.WallLedger.join_path
#print axioms Kasumi.WallLedger.anchor_path
#print axioms Kasumi.WallLedger.agree_edge
#print axioms Kasumi.WallLedger.integer_paths
#print axioms Kasumi.WallLedger.rooted_checked
#print axioms Kasumi.WallLedger.always_routable
#print axioms Kasumi.WallLedger.step_polar
#print axioms Kasumi.WallLedger.dual_k
#print axioms Kasumi.WallLedger.single_checked
