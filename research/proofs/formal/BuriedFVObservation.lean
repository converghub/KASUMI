import BuriedFVPriorCertificate

/-! Conservative observations at every admissible time and every transverse offset location. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

structure Data (a : Range) where
  count : ℕ
  mass : ℝ → Icc (0:ℝ) (window a) → I → ℝ
  momentum : ℝ → Icc (0:ℝ) (window a) → I → V → ℝ
  energy : ℝ → Icc (0:ℝ) (window a) → I → ℝ

def observation : Data a where
  count := T.points.length
  mass := fun y t i => Buried.read D b y α T t (fun q => (q i).ρ)
  momentum := fun y t i k => Buried.read D b y α T t (fun q => (q i).ρ*(q i).v k)
  energy := fun y t i => Buried.read D b y α T t
    (fun q => FrontHeat.E (g L hL i) (q i))

theorem same_data {S : Train a} (hn : S.points.length=T.points.length) :
    observation D α L hL b S = observation D α L hL b T := by
  unfold observation
  congr 1
  · funext y t i
    exact same_cells D b y α _ _ hn _ fun u v => mass_equal u D b y α i v _
  · funext y t i k
    exact same_cells D b y α _ _ hn _ fun u v => momentum_equal u D b y α i v _ k
  funext y t i
  exact same_cells D b y α _ _ hn _ fun u v => energy_equal u D b y α L hL i v _

def replicate (N : ℕ) (u : Admits a p) : Train a where
  points := List.replicate N p
  valid := by
    intro x hx
    have he := (List.mem_replicate.mp hx).2
    subst x
    exact u

theorem copies (N : ℕ) (u : Admits a p) : (replicate N u).points.length = N :=
  List.length_replicate

theorem copied_sum (N : ℕ) (u : Admits a p) (f : ℝ → ℝ) :
    testSum (replicate N u).points f = N*f p := by
  rw [←copies N u,←test_constant,copies]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [(List.mem_replicate.mp hx).2]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.same_data
#print axioms Kasumi.BuriedFV.copies
#print axioms Kasumi.BuriedFV.copied_sum
