import CoulombR12.PieceDetails.Series
import CoulombR12.PieceDetails.PenaltySum

/-! Remove the penalties and sum over an arbitrary family of stamped trees of bounded size. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PieceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph

variable {V : Type*} {A B C D : Finset (Sym2 V)} {r x y : V} {g : ℕ}

theorem bounded_sum {K : ℕ} (hk : 10 ≤ K) {δ δ' : ℝ}
    (hd : 0 < δ) (hu : δ < 1/10) (hδ : δ < δ') (k : ℕ) :
    let r := firstRank (K:=K) (by omega) δ (-64)
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ} (F : Finset (Sym2 V)) {M : ℝ}, 0 < M →
    ∀ (w : Sym2 V → ℝ), (∀ e, 0 ≤ w e) → ∀ (wl : Sym2 V → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) →
    (∀ j ≤ r, rankSum F (weightP (G:=G) M c B (Real.log N) w wl) j ≤ N ^ rankThreshold K δ j) →
    ∀ s : Finset (ConnStampedSubgraph G (Fin m)),
    (∀ X ∈ s, X.1.sub.coe.IsAcyclic ∧ edgeCount X.1 ≤ k) →
    ∑ X ∈ s, edgeWeightProd wl X.1 ≤ N^(1+δ') := by
  intro r
  let g := firstRank (K:=K) (by omega) δ (-30)
  let a := (δ'-δ)/2
  have ha : 0 < a := by unfold a;linarith
  filter_upwards [remove k hδ,eventually_gt_atTop 0] with B big hb
  intro c hc
  filter_upwards [big c hc,from_thresholds.{u} hk hd hu,eventually_gt_atTop 1,
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (2*((g:ℝ)+1)))] with N hn hsum hN hC
  intro V _ G m F M hm w hw wl hp hz s hs
  have np : 0 < N := by linarith
  have lp := Real.log_pos hN
  let W : ConnStampedSubgraph G (Fin m) → ℝ := weightP M c B (Real.log N) w wl
  have wp : ∀ X, 0 ≤ W X := weightP_nonneg _ _ _ _ _ _ hp
  obtain ⟨L,hL,hupp⟩ := hsum F W wp hz s (fun X hx => (hs X hx).1)
  calc
    _ ≤ ∑ X ∈ s, N^a * ((L X).map W).prod := by
      refine Finset.sum_le_sum fun X hx => ?_
      have bound := (penalty (hL X hx) hc hb lp (hs X hx).2).trans hn
      unfold W
      rw [
        price (hL X hx) (hs X hx).1 hm w hw wl c B (Real.log N),←mul_assoc,
        Real.rpow_def_of_pos np,← Real.exp_add]
      apply le_mul_of_one_le_left (edgeWeightProd_nonneg wl hp _)
      exact Real.one_le_exp_iff.mpr (by unfold a; linarith only [bound])
    _ ≤ N^a * (2*((g:ℝ)+1)*N^(1+δ)) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hupp (by positivity)
    _ ≤ N^a * (N^a*N^(1+δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
    _ = _ := by
      rw [←Real.rpow_add np,←Real.rpow_add np]
      congr 1
      unfold a
      ring

end
end CoulombR12.PieceDetails
