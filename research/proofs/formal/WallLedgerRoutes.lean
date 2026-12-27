import WallLedgerIntegers

/-! Signed integer routing along root paths. A path family may use a
different root in every connected component, and need not be a tree.
The numerical checker repeats the node balances without constructing
this path matrix. -/

namespace Kasumi.WallLedger
open Finset
variable {V E : Type*} [Fintype E] [DecidableEq V] (m : Incidence V E)

def Paths (root : V → V) (paths : V → E → ℤ) :=
  (∀ f, root (m.dst f) = root (m.src f)) ∧
  ∀ v i, netZ m (paths v) i = (if v=i then 1 else 0) - (if root v=i then 1 else 0)

def route (paths : V → E → ℤ) (c : E → ℤ) (e : E) :=
  ∑ f, c f * (paths (m.dst f) e - paths (m.src f) e)

theorem netZ_add (c d : E → ℤ) (i : V) :
    netZ m (c+d) i = netZ m c i + netZ m d i := by
  simp [netZ,mul_add,sum_add_distrib]

theorem netZ_sub (c d : E → ℤ) (i : V) :
    netZ m (c-d) i = netZ m c i - netZ m d i := by
  simp [netZ,mul_sub,sum_sub_distrib]

theorem edge_path [DecidableEq E] (e : E) (i : V) :
    netZ m (fun f => if f=e then 1 else 0) i =
      (if m.dst e=i then 1 else 0) - (if m.src e=i then 1 else 0) := by
  simp [netZ,mul_ite]

theorem extend_path [DecidableEq E] {p : E → ℤ} {r : V} {e : E}
    (hp : ∀ i, netZ m p i = (if m.src e=i then 1 else 0) - (if r=i then 1 else 0)) (i : V) :
    netZ m (p + fun f => if f=e then 1 else 0) i =
      (if m.dst e=i then 1 else 0) - (if r=i then 1 else 0) := by
  rw [netZ_add,hp,edge_path]
  abel

theorem reverse_path [DecidableEq E] {p : E → ℤ} {r : V} {e : E}
    (hp : ∀ i, netZ m p i = (if m.dst e=i then 1 else 0) - (if r=i then 1 else 0)) (i : V) :
    netZ m (p - fun f => if f=e then 1 else 0) i =
      (if m.src e=i then 1 else 0) - (if r=i then 1 else 0) := by
  rw [netZ_sub,hp,edge_path]
  abel

theorem route_identity (paths : V → E → ℤ) (c : E → ℤ) (i : V) :
    netZ m (route m paths c) i =
      ∑ f, c f * (netZ m (paths (m.dst f)) i - netZ m (paths (m.src f)) i) := by
  simp only [netZ,route,mul_sum,←sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ _ => by ring

theorem route_balance {root : V → V} {paths : V → E → ℤ} (hp : Paths m root paths)
    (c : E → ℤ) (i : V) :
    netZ m (route m paths c) i = netZ m c i := by
  rw [route_identity]
  refine sum_congr rfl fun f _ => ?_
  rw [hp.2,hp.2,hp.1]
  ring

theorem route_accept {root : V → V} {paths : V → E → ℤ} (hp : Paths m root paths)
    (a : E → ℤ) (p : V → ℤ) :
    Accept m a p (route m paths (step m a p)) :=
  route_balance m hp _

theorem net_duality [Fintype V] (c : E → ℤ) (a : V → ℤ) :
    (∑ v, netZ m c v * a v) = ∑ f, c f * (a (m.dst f)-a (m.src f)) := by
  simp only [netZ,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  simp [sub_mul,ite_mul,sum_sub_distrib]
  ring

theorem route_from_residual [Fintype V] (paths : V → E → ℤ) (c : E → ℤ) (e : E) :
    route m paths c e = ∑ v, netZ m c v * paths v e := by
  exact (net_duality m c (fun v => paths v e)).symm

theorem component_balance [Fintype V] (root : V → V)
    (hr : ∀ f, root (m.dst f) = root (m.src f)) (c : E → ℤ) (r : V) :
    (∑ v, netZ m c v * (if root v=r then 1 else 0)) = 0 := by
  rw [net_duality m c (fun v => if root v=r then 1 else 0)]
  simp [hr]

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.netZ_add
#print axioms Kasumi.WallLedger.netZ_sub
#print axioms Kasumi.WallLedger.edge_path
#print axioms Kasumi.WallLedger.extend_path
#print axioms Kasumi.WallLedger.reverse_path
#print axioms Kasumi.WallLedger.route_identity
#print axioms Kasumi.WallLedger.route_balance
#print axioms Kasumi.WallLedger.route_accept
#print axioms Kasumi.WallLedger.net_duality
#print axioms Kasumi.WallLedger.route_from_residual
#print axioms Kasumi.WallLedger.component_balance
