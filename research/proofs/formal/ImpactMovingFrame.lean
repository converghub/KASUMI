import ImpactMovingMesh

/-! Conormals of moving sheets and powers of general surface loads.
The density of power changes by the force dotted with the boost, while
the three caloric entries remain fixed. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Boost
open Coupled PhaseAffine Finset

def rates (c : Vec) (u : Flow.Rates) : Flow.Rates :=
  { u with power := u.power + dot u.force c }

def loads (c : Vec) {I : Type} (J : Flow.Loads I) : Flow.Loads I :=
  fun e i => rates c (J (edge (-c) e) i)

variable (c : Vec) {I : Type}

theorem rates_zero (u : Flow.Rates) : rates 0 u = u := by simp [rates,dot]

theorem rates_add (d : Vec) (u : Flow.Rates) :
    rates d (rates c u) = rates (c+d) u := by
  simp only [rates,Contact.dot_add,add_assoc]

theorem rates_physical (a w s j : ℝ) (f : Vec) (e : ℝ) :
    rates c (Flow.physical a w s j f e) = Flow.physical a w s j f (e + dot f c) := by
  simp only [rates,Flow.physical,dot,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,mul_assoc]

theorem rates_silent : rates c Flow.silent = Flow.silent := by
  simp [rates,Flow.silent,dot]

theorem loads_edge (J : Flow.Loads I) (e : Flow.Face I) (i : I) :
    loads c J (edge c e) i = rates c (J e i) := by
  rw [loads,edge_cancel]

theorem loads_zero (J : Flow.Loads I) : loads 0 J = J := by
  funext e i
  rw [loads,neg_zero,edge_zero,rates_zero]

theorem loads_add (d : Vec) (J : Flow.Loads I) : loads d (loads c J) = loads (c+d) J := by
  funext e i
  simp only [loads,rates_add,edge_add,neg_add_rev]

theorem loads_cancel (J : Flow.Loads I) : loads (-c) (loads c J) = J := by
  rw [loads_add,add_neg_cancel,loads_zero]

variable {g : Graph} {x : X} {n : Vec} {D a : ℝ} {l r : Body}

theorem space_graph (hg : g.n ≠ 0) (x : X) :
    Flow.space (graph c g) x = Flow.space g (pull c x) := by
  funext j
  rw [Flow.space,level_graph c hg,dx_space]
  rfl

theorem speed_graph (hg : g.n ≠ 0) (x : X) :
    Flow.speed (graph c g) x = Flow.speed g (pull c x) + dot (Flow.space g (pull c x)) c := by
  simp only [Flow.speed,level_graph c hg,dx_time,Flow.space,dot,mul_comm (c _)]
  ring

theorem frame (hg : g.n ≠ 0) (h : Flow.Frame g (pull c x) n D a) :
    Flow.Frame (graph c g) x n (D + dot n c) a := by
  refine ⟨h.area,h.unit,?_,?_⟩
  · rw [space_graph c hg]
    exact h.spatial
  simp only [speed_graph c hg,h.temporal,dot,h.spatial,mul_add,mul_sum,mul_assoc]

theorem instant (hg : g.n ≠ 0) (h : Flow.Instant g (pull c x) l r) :
    Flow.Instant (graph c g) x (body c l) (body c r) :=
  ⟨(space_graph c hg x).trans h.clock,h.density,congrArg (· + c) h.velocity,h.caloric,h.stored⟩

theorem through_carry (hg : g.n ≠ 0) (C : Current) (x : X) :
    Flow.through (graph c g) x (carry c C) = Flow.through g (pull c x) C := by
  rw [Flow.through,level_graph c hg]
  exact transport_carry c C (level g) x

theorem carrier (hg : g.n ≠ 0) (b : Body) (x : X) :
    Flow.carrier (graph c g) x (body c b) = Flow.carrier g (pull c x) b := by
  rw [Flow.carrier,mass_body,through_carry c hg]
  rfl

theorem charge (hg : g.n ≠ 0) (b : Body) (x : X) (k : Axis) :
    Flow.charge (graph c g) x (body c b) k = Flow.charge g (pull c x) b k := by
  have e : Flow.row (body c b) (.column k) = carry c (Flow.row b (.column k)) := by
    simp only [Flow.row,Flow.solidOnly,column_body,show (body c b).solid = b.solid from rfl]
    split
    · rfl
    funext j z
    simp [carry]
  rw [Flow.charge,e,through_carry c hg]
  rfl

theorem same_material (hg : g.n ≠ 0) (h : Flow.SameMaterial g (pull c x) l r) :
    Flow.SameMaterial (graph c g) x (body c l) (body c r) := by
  rw [Flow.SameMaterial,carrier c hg]
  exact h

theorem compatible (hg : g.n ≠ 0) (h : Flow.Compatible g (pull c x) l r) :
    Flow.Compatible (graph c g) x (body c l) (body c r) := by
  rw [Flow.Compatible,carrier c hg,space_graph c hg,speed_graph c hg]
  exact fun hm hs k => rank_one c (h hm hs k)

theorem joint (hg : g.n ≠ 0) {u : Flow.Rates} (h : Flow.Joint g (pull c x) l r u) :
    Flow.Joint (graph c g) x (body c l) (body c r) (rates c u) := by
  cases h with
  | time h =>
    rw [rates_silent]
    exact .time (instant c hg h)
  | moving f h =>
    rw [rates_physical]
    exact .moving (frame c hg f) (law c h)

end Kasumi.Impact.Atlas.Boost
#print axioms Kasumi.Impact.Atlas.Boost.rates_zero
#print axioms Kasumi.Impact.Atlas.Boost.rates_add
#print axioms Kasumi.Impact.Atlas.Boost.rates_physical
#print axioms Kasumi.Impact.Atlas.Boost.rates_silent
#print axioms Kasumi.Impact.Atlas.Boost.loads_edge
#print axioms Kasumi.Impact.Atlas.Boost.loads_zero
#print axioms Kasumi.Impact.Atlas.Boost.loads_add
#print axioms Kasumi.Impact.Atlas.Boost.loads_cancel
#print axioms Kasumi.Impact.Atlas.Boost.space_graph
#print axioms Kasumi.Impact.Atlas.Boost.speed_graph
#print axioms Kasumi.Impact.Atlas.Boost.frame
#print axioms Kasumi.Impact.Atlas.Boost.instant
#print axioms Kasumi.Impact.Atlas.Boost.through_carry
#print axioms Kasumi.Impact.Atlas.Boost.carrier
#print axioms Kasumi.Impact.Atlas.Boost.charge
#print axioms Kasumi.Impact.Atlas.Boost.same_material
#print axioms Kasumi.Impact.Atlas.Boost.compatible
#print axioms Kasumi.Impact.Atlas.Boost.joint
