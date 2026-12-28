import ExtraLowerScan

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
namespace Track
variable {I A : Type} [DecidableEq I] {go : I → A → I} {f g : I → A → ℝ}
  {x y : I} {P Q L : List A} {n : ℕ} {B D : ℝ} {c : I → ℝ}
variable [Fintype I] {M : ℝ}

theorem no_loop (hw : Windows go f g n c) (hc : ∀ z, 0 ≤ c z)
    (hs : ∑ i, c i ≤ D) (hn : 0 < n)
    (hcut : ∀ z L, finish go z L = z → 0 < value go f z L →
      n ≤ L.length ∧ D < value go g z L) (x : I) (P : List A)
    (he : finish go x P = x) : value go f x P ≤ 0 := by
  by_contra! hv
  obtain ⟨y,L,⟨hl,hv⟩,hL⟩ :=
    least_walk (fun z W => finish go z W = z ∧ 0 < value go f z W) ⟨x,P,he,hv⟩
  have hm (z : I) (U : List A) (hu : U.length < L.length) (he : finish go z U = z) :
      value go f z U ≤ 0 := le_of_not_gt fun hv => hL z U hu ⟨he,hv⟩
  have hb := rotate hl hv hm
  have hbest : Best go f y L := by simpa [finish] using hb [] L rfl
  have hf := hbest.clean hm
  obtain ⟨hk,ht⟩ := hcut y L hl hv
  have hc' := good_turns hw hk hb hl hn
  have hj : value go (fun i _ => c i) y L ≤ ∑ i, c i := sum_bound hc (fun _ _ => le_rfl) hf
  exact (not_le.mpr ht) ((hc'.trans hj).trans hs)

omit [DecidableEq I] [Fintype I] in
theorem value_le (hfg : ∀ z d, f z d ≤ g z d) (x : I) (P : List A) :
    value go f x P ≤ value go g x P := by
  induction P generalizing x with
  | nil => simp [value]
  | cons d P ih => exact add_le_add (hfg x d) (ih (go x d))

theorem capped (hw : Windows go f g n c) (hc : ∀ z, 0 ≤ c z)
    (hs : ∑ i, c i ≤ D) (hn : 0 < n)
    (hg : ∀ z d, g z d ≤ B) (hb : 0 ≤ B)
    (hfg : ∀ z d, f z d ≤ g z d)
    (hcut : ∀ z L, finish go z L = z → 0 < value go f z L →
      n ≤ L.length ∧ D < value go g z L)
    (hM : D + (n-1:ℝ)*B ≤ 2*M) :
    ∃ ψ : I → ℝ, (∀ z, |ψ z| ≤ M) ∧ ∀ z d, f z d + ψ (go z d) ≤ ψ z := by
  have hloop := no_loop hw hc hs hn hcut
  refine potential (fun z L _ => hloop z L) ?_
  intro x P _
  by_contra! hv
  obtain ⟨y,L,hy,hL⟩ :=
    least_walk (fun z W => 2*M < value go f z W) ⟨x,P,hv⟩
  have ht : Best go f y L := fun W hW _ =>
    lt_of_le_of_lt (le_of_not_gt (hL y W hW)) hy
  have hf := ht.clean (fun z U _ => hloop z U)
  have ha := scan hw hg hb hc ht
  have hj : value go (fun i _ => c i) y L ≤ D :=
    (sum_bound hc (fun _ _ => le_rfl) hf).trans hs
  have hk := hy.trans_le (value_le hfg y L)
  have h1 := mul_lt_mul_of_pos_left hk (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have h2 := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) n)
  have h3 := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [h1,h2,h3,ha,score_le (go:=go) hg hb y L n,loss_le hb L hn]

end Track

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Track.no_loop
#print axioms Kasumi.Grid.Extra.Track.capped
