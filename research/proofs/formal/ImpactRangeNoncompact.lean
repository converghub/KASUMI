import ImpactRangeFamilies

/-! Lack of compactness under material selection. A single sequence of shock targets can be fitted on every finite subset, but by no common choice on the whole sequence. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Realization
open Coupled MeasureTheory Set Filter
open scoped Topology

open Cylinder
open Crossing (Profile Params)
open Rail (Rig Drive)
open Rim (Arc)

variable {f g : Profile} {S : Set ℝ} {μ : Measure ℝ} {h : ℝ}

variable {r q : Rig} {c : Arc} {T a b M N ω ρ : ℝ} {v : Vec} {x : Channels}

variable {B J Q A : ℝ} {d : Drive}

variable {ν k ξ L D : ℝ}

variable (t : Trial) (G : StiffPhase.EOS)


def thin (t : Trial) (i : ℕ) : Trial :=
  {t with x := Function.update t.x 0
               (visible t.p t.c t.T t.a t.b t.S t.f + exposure t.T t.a t.b/(i+1:ℝ))}

theorem thin_surplus (i : ℕ) : surplus (thin t i) = 1/(i+1:ℝ) := by
  simp only [surplus,thin,Function.update_self,add_sub_cancel_left]
  have hp := exposed t
  field_simp
  ring

theorem thin_line (i : ℕ) : aligned (thin t i) ν k ↔ aligned t ν k := by
  simp [aligned,Line,Tail,demand,thin]

theorem finite_success (hν : 0 < ν) (hk : 0 < k) (he : ξ ∈ Ioo (0:ℝ) 1)
    (hs : room t) (ht : aligned t ν k) {ι : Type*} [Finite ι] (indices : ι → ℕ) :
    Campaign (fun j => thin t (indices j)) G ν k ξ := by
  apply (finite_campaign (fun j => thin t (indices j)) G hν hk he (fun _ => hs)).mpr
  intro j
  rw [thin_line,thin_surplus]
  exact ⟨ht,by positivity⟩

theorem infinite_failure (hν : 0 < ν) (he : ξ ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    ¬ Campaign (thin t) G ν k ξ := by
  rintro ⟨H,_,_,_,_,hh⟩
  obtain ⟨_,_,D,hD,hd⟩ := necessary_data (thin t) H hν he hh
  have h := mul_pos hD (growth_pos t.p)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(D*growth t.p))
  have hi := hd n
  rw [thin_surplus] at hi
  change D*growth t.p ≤ _ at hi
  rw [div_lt_iff₀ h] at hn
  rw [le_div_iff₀ (by positivity)] at hi
  linarith only [hi,h,hn]

end Kasumi.Impact.Atlas.Realization
#print axioms Kasumi.Impact.Atlas.Realization.thin_surplus
#print axioms Kasumi.Impact.Atlas.Realization.thin_line
#print axioms Kasumi.Impact.Atlas.Realization.finite_success
#print axioms Kasumi.Impact.Atlas.Realization.infinite_failure
