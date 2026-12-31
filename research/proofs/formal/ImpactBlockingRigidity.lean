import ImpactBlockingTangent

/-! A necessary tangency condition on every differentiable observation path.
In particular, a scalar sensor must be constant only along directions annihilated
by the active gradient if it is to attain the optimal uniform guarantee. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

open Filter
open scoped Topology

variable {j : ι} {X Y : ℝ → ℝ} {a b c : ℝ}

theorem path_derivative (hX : HasDerivAt X a 0) (hY : HasDerivAt Y b 0) :
    let z := Quadratic.upper t τ σ (A j)
    HasDerivAt (fun x => high t τ σ A (X x,Y x) j)
      (gx z (X 0,Y 0)*a + gy z (X 0,Y 0)*b) 0 := by
  let z := Quadratic.upper t τ σ (A j)
  have he := (((hasDerivAt_const (0:ℝ) (z.e+z.d*0)).add
    (hX.const_mul z.a)).add (hY.const_mul z.b)).sub
    (((hX.pow 2).add (hY.pow 2)).const_mul (z.k/2))
  dsimp only
  convert he using 1
  simp only [gx,gy,z,Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one]
  ring

variable {w : Weights (Cut ι)} {i : ι} {g : Quote → ℝ}

theorem necessary_slope [Finite ι] [Nonempty ι] (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Stationary (width t τ σ p q A) u r w) (hu : 0 < u)
    (hx : p < r.1) (hy : q < r.2) (hm : Minima t τ σ A r i j)
    (hj : ∀ k, j ≠ k → high t τ σ A r j < high t τ σ A r k)
    (hg : Risk t τ σ p q A g (u/2)) (hX : HasDerivAt X a 0) (hY : HasDerivAt Y b 0)
    (h0 : (X 0,Y 0) = r) (hd : HasDerivAt (fun x => g (X x,Y x)) c 0) :
    let z := Quadratic.upper t τ σ (A j)
    c = gx z r*a + gy z r*b := by
  have he := touches ht hp hq ha hn h hu hx hy hm hg
  have hf := tangent_bound ht hp hq ha hn h hu hx hy hm hj hg
  have hc := (hX.prodMk hY).continuousAt
  have hm' : IsLocalMin (fun x => g (X x,Y x) - high t τ σ A (X x,Y x) j) 0 := by
    rw [← h0] at hf
    filter_upwards [hc.eventually hf] with x hs
    change g (X 0,Y 0) - high t τ σ A (X 0,Y 0) j ≤ _
    rw [h0,he]
    linarith only [hs]
  have hh := hm'.hasDerivAt_eq_zero
    (hd.sub (path_derivative (A := A) (t := t) (τ := τ) (σ := σ) (j := j) hX hY))
  rw [h0] at hh
  exact sub_eq_zero.mp hh

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.path_derivative
#print axioms Kasumi.Impact.Envelope.Blocking.necessary_slope
