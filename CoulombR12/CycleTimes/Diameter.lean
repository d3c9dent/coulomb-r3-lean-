import CoulombR12.CycleTimes.Basic

/-! The endpoint expression in the graph library equals the metric diameter of the quantile union. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {N D Z d a t b c α β ψ ε ν L K M γ C δ : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {G : SimpleGraph (Fin n)} {i : Sym2 (Fin n)}

attribute [local irreducible] Sync.size
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem diameter {V : Type u} (q : Sym2 V → ℝ → ℝ)
    (hq : ∀ e, Monotone (q e)) (C : Finset (Sym2 V)) (ne : C.Nonempty) :
    diam (⋃ e ∈ C, interquartileInterval q e) = cycleSpan q C ne := by
  let U := ⋃ e ∈ C, interquartileInterval q e
  let a := cycleLeft q C ne
  let b := cycleRight q C ne
  have l : a ≤ b := sub_nonneg.mp (cycleSpan_nonneg q hq C ne)
  have incl : U ⊆ Icc a b := by
    refine iUnion₂_subset fun e he => Icc_subset_Icc ?_ ?_
    · exact Finset.inf'_le (fun e => q e (1/4)) he
    exact Finset.le_sup' (fun e => q e (3/4)) he
  have ha : a ∈ U := by
    obtain ⟨i,h,w⟩ := Finset.exists_mem_eq_inf' ne (fun e => q e (1/4))
    exact mem_iUnion₂.mpr ⟨i,h,show a ∈ Icc (q i (1/4)) (q i (3/4)) from
      ⟨w.ge,w.le.trans (hq i (by norm_num))⟩⟩
  have hb : b ∈ U := by
    obtain ⟨i,h,w⟩ := Finset.exists_mem_eq_sup' ne (fun e => q e (3/4))
    exact mem_iUnion₂.mpr ⟨i,h,show b ∈ Icc (q i (1/4)) (q i (3/4)) from
      ⟨(hq i (by norm_num)).trans w.ge,w.le⟩⟩
  apply le_antisymm ((diam_mono incl (isBounded_Icc a b)).trans_eq (Real.diam_Icc l))
  have m := dist_le_diam_of_mem ((isBounded_Icc a b).subset incl) hb ha
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)] at m
  exact m

theorem quart_diam (h : Graph.Setup P) (off : ¬marked B u.ψ (f i)) :
    diam (interquartileInterval (clock B u ∘ f) i) = quart B u (f i) := by
  have m := mono h B u (f i)
  exact (Real.diam_Icc (m (by norm_num : (1:ℝ)/4 ≤ 3/4))).trans (Moments.clock_width off)

end
end CoulombR12.CycleTimes
