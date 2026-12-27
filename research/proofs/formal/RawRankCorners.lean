import RawRankPrecision

/-! If both corners of the compressed rational interval pass the pencil test, no product search or root isolation is necessary. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

def validate (o : PressureScan.Data) (J : Span) :=
  let M := matrices o
  decide (J.1≤J.2 ∧ (limitsQ o).1≤J.1 ∧ J.2≤(limitsQ o).2 ∧
    checkAll M J.1=.eq ∧ checkAll M J.2=.eq)

theorem test_real (o : PressureScan.Data) (c : ℚ) :
    checkAll (matrices o) c=.eq ↔ Fiber.Fits (matrices o) c := by
  rw [same_check,←Kasumi.Cut.group_real,group_accept]
  rfl

theorem validated (h : validate o J=true) : Extremes o [spanBand J] J.1 J.2 := by
  rw [validate,decide_eq_true_eq,test_real,test_real] at h
  obtain ⟨hl,hm,hn,hu,hv⟩ := h
  have h₁ : (J.1:ℝ)≤J.2 := by exact_mod_cast hl
  have h₂ : ((limitsQ o).1:ℝ)≤J.1 := by exact_mod_cast hm
  have h₃ : (J.2:ℝ)≤(limitsQ o).2 := by exact_mod_cast hn
  refine ⟨⟨⟨⟨h₂,h₁.trans h₃⟩,hu,?_⟩,?_⟩,⟨⟨⟨h₂.trans h₁,h₃⟩,hv,?_⟩,?_⟩⟩
  · rw [List.forall_mem_singleton,span_holds];exact ⟨le_rfl,h₁⟩
  · intro x hx
    exact ((span_holds _).mp (hx.2.2 _ (List.mem_singleton_self _))).1
  · rw [List.forall_mem_singleton,span_holds];exact ⟨h₁,le_rfl⟩
  · intro x hx
    exact ((span_holds _).mp (hx.2.2 _ (List.mem_singleton_self _))).2

theorem full_interval (h : validate o (bundle o rs)=true) :
    Legal (matrices o) (evidence o rs) (limitsQ o) x ↔ x∈Fiber.interval (bundle o rs) :=
  ⟨between_extrema (validated h),fun hx => convex_span (rs:=rs) (validated h) hx⟩

theorem interval_real (h : Basis o a) (hc : Chain B) (hn : o.n=B.length)
    (hv : validate (plain o) (bundle (plain o) (cuts B))=true) :
    x∈Fiber.interval (bundle (plain o) (cuts B)) ↔
      ∃ A : Train a, FromRaw D g y₀ α o B A ∧ x=Buried.product A := by
  rw [←full_interval hv,conforms_iff D g y₀ α (plain_basis h),exact_raw D g y₀ α h hc hn]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.test_real
#print axioms Kasumi.RawRank.validated
#print axioms Kasumi.RawRank.full_interval
#print axioms Kasumi.RawRank.interval_real
