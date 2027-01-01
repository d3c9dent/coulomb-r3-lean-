import CoulombR12.Start.Chords
import CoulombR3.Section3.PinsSum

/-! Summing stamps on a fixed graph does not require a unique initial
stamp. In particular, this applies to the uniform law on marked edges. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Reduction Counting Start
namespace CoulombR12.Opening
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {n m k g : ℕ}
  {N M R C L A B t r u ζ δ ξ : ℝ} {w : Sym2 V → ℝ} {J : Finset (Sym2 V)}

variable {H : G.Subgraph} {P : Item G m → Prop} {wl : Sym2 V → Fin m → ℝ}

def put (H : G.Subgraph) (c : H.Connected) (σ : ↥(edges H) → Fin m) : Item G m :=
  ⟨{ sub := H
     stamp := fun e => if h : e ∈ edges H then some (σ ⟨e,h⟩) else none
     stamp_support := fun e => by
       by_cases h : e ∈ edges H
       · simp only [h,↓reduceDIte,ne_eq,reduceCtorEq,not_false_eq_true,true_iff]
         exact (Set.Finite.mem_toFinset _).mp h
       · simp only [h,↓reduceDIte,ne_eq,not_true_eq_false,false_iff]
         exact fun b => h ((Set.Finite.mem_toFinset _).mpr b) },c⟩

theorem put_inj (H : G.Subgraph) (c : H.Connected) : Injective (put (m:=m) H c) := by
  intro σ τ h
  funext ⟨e,he⟩
  have x := congrArg (fun W : Item G m => W.1.stamp e) h
  simpa only [put,he,↓reduceDIte, Option.some.injEq] using x

theorem in_put (c : H.Connected) (X : Item G m) (e : X.1.sub = H) :
    X ∈ Finset.univ.image (put H c) := by
  subst H
  have h (i : ↥(edges X.1.sub)) : ∃ l, X.1.stamp i.1 = some l :=
    Option.ne_none_iff_exists'.mp ((X.1.stamp_support _).mpr ((Set.Finite.mem_toFinset _).mp i.2))
  choose σ q using h
  refine Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,Subtype.ext (StampedSubgraph.ext rfl ?_)⟩
  funext j
  by_cases g : j ∈ edges X.1.sub
  · simpa only [put,g,↓reduceDIte] using (q ⟨j,g⟩).symm
  · have a : j ∉ X.1.sub.edgeSet := fun b => g ((Set.Finite.mem_toFinset _).mpr b)
    simp [put,g,X.1.stamp_eq_none_of_not_mem a]

theorem put_prod (c : H.Connected) (σ : ↥(edges H) → Fin m) :
    edgeWeightProd wl (put H c σ).1 = ∏ e : ↥(edges H), wl e.1 (σ e) := by
  unfold edgeWeightProd
  rw [show edgeFinset (put H c σ).1 = edges H from rfl,← Finset.prod_coe_sort (edges H)]
  apply Finset.prod_congr rfl
  intro ⟨e,he⟩ _
  simp [put,he]

theorem stamps_total (c : H.Connected) (nn : ∀ e l, 0 ≤ wl e l)
    (hs : ∀ e, ∑ l, wl e l = w e) :
    (∑ X ∈ Pins.stampFibre P H, edgeWeightProd wl X.1) ≤ ∏ e ∈ edges H, w e := by
  have sub : Pins.stampFibre P H ⊆ Finset.univ.image (put H c) :=
    fun X g => in_put c X (Pins.stampFibre_mem.mp g).2
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun X _ _ =>
    edgeWeightProd_nonneg wl nn X.1)).trans_eq ?_
  rw [Finset.sum_image (put_inj H c).injOn]
  simp_rw [put_prod]
  exact sum_stampings_edgeWeightProd w wl hs H

theorem stamps_estimate (c : H.Connected) (nn : ∀ e l, 0 ≤ wl e l)
    (hs : ∀ e, ∑ l, wl e l = w e) (hp : 0 ≤ L) :
    (∑ X ∈ Pins.stampFibre P H, weightP M A B L w wl X) ≤
      capFactor M w H * ∏ e ∈ edges H, w e := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (stamps_total (P:=P) c nn hs) (capFactor_pos ..).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X hx => ?_
  rw [weightP,(Pins.stampFibre_mem.mp hx).2,mul_assoc]
  have h : 0 ≤ penaltyS A B L X.1 := by unfold penaltyS; positivity
  exact mul_le_of_le_one_left (mul_nonneg (capFactor_pos ..).le (edgeWeightProd_nonneg wl nn X.1))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))
end
end CoulombR12.Opening
