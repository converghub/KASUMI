import FanIteration

/-! Chronological nonuniform steps. The policy may use any finite iteration count on each step or the fully implicit endpoint. The product formula is equivalent to the sequence of conservative equations. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

abbrev Policy := ℝ → ℝ → Option ℕ
def implicitRule : Policy := fun _ _ => none
def picardRule (n : ℕ) : Policy := fun _ _ => some n
def product (σ : Policy) (b : ℝ → ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _,[] => 1
  | t,δ::ds => attenuation (b t δ) (σ t δ)*product σ b (t+δ) ds
structure Schedule (a : Range) (t : ℝ) (H : List ℝ) : Prop where
  time : 0 ≤ t
  steps : ∀ δ ∈ H, 0 ≤ δ
  stop : t+H.sum ≤ window a

def track (σ : Policy) : ℝ → List ℝ → Cell → Cell → Prop
  | _,[],q,r => r=q
  | t,δ::ds,q,r => ∃ e, transition D B z L hL t δ q e (σ t δ) ∧ track σ (t+δ) ds e r

def finalT (a : Range) (α : ℝ) (σ : Policy) (H : List ℝ) :=
  profile (initialMean a α*product σ meanScale 0 H) (startGap a*product σ (gapScale a) 0 H)
def finalCell (a : Range) (D B z α : ℝ) (σ : Policy) (H : List ℝ) :=
  row a D B z H.sum (finalT a α σ H)

theorem schedule_step (hs : Schedule a t (δ::H)) :
    Stencil a t δ ∧ Schedule a (t+δ) H := by
  have hh := hs.steps δ List.mem_cons_self
  have hv : ∀ x ∈ H, 0 ≤ x := fun x hx => hs.steps x (List.mem_cons_of_mem _ hx)
  have hu := hs.stop
  rw [List.sum_cons,←add_assoc] at hu
  exact ⟨⟨hs.time,hh,(le_add_of_nonneg_right (List.sum_nonneg hv)).trans hu⟩,
    ⟨add_nonneg hs.time hh,hv,hu⟩⟩

theorem end_time (hs : Schedule a 0 H) : H.sum ∈ Icc (0:ℝ) (window a) :=
  ⟨List.sum_nonneg hs.steps,by simpa using hs.stop⟩

variable (σ : Policy)
theorem track_iff (hs : Schedule a t H) (hp : admissibleProfile c d) :
    track D B z L hL σ t H (row a D B z t (profile c d)) r ↔
      r=row a D B z (t+H.sum) (profile (c*product σ meanScale t H)
        (d*product σ (gapScale a) t H)) := by
  induction H generalizing t c d with
  | nil => simp [track,product]
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    rw [track]
    simp only [transition_iff D B z L hL h₁ hp,exists_eq_left,stage,
      ih h₂ (updated_profile h₁ (σ t δ) hp),product,List.sum_cons,mul_assoc,add_assoc]

theorem profile_end (hs : Schedule a t H) (hp : admissibleProfile c d) :
    admissibleProfile (c*product σ meanScale t H) (d*product σ (gapScale a) t H) := by
  induction H generalizing t c d with
  | nil => simpa [product] using hp
  | cons δ H ih =>
    obtain ⟨h₁,h₂⟩ := schedule_step hs
    simpa only [product,mul_assoc] using ih h₂ (updated_profile h₁ (σ t δ) hp)

theorem final_positive (hs : Schedule a 0 H) : positive (finalT a α σ H) :=
  profile_positive (profile_end σ hs ⟨(gap_floor a).le,mean_floor α a⟩)

theorem final_iff (hs : Schedule a 0 H) :
    track D B z L hL σ 0 H (initialRow a D B z α) r ↔ r=finalCell a D B z α σ H := by
  simpa only [initialRow,initialT,finalCell,finalT,zero_add] using
    (track_iff (r:=r) D B z L hL σ hs ⟨(gap_floor a).le,mean_floor α a⟩)

end Kasumi.Fan
#print axioms Kasumi.Fan.schedule_step
#print axioms Kasumi.Fan.end_time
#print axioms Kasumi.Fan.track_iff
#print axioms Kasumi.Fan.profile_end
#print axioms Kasumi.Fan.final_positive
#print axioms Kasumi.Fan.final_iff
