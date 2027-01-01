import CoulombR12.StartSeries.Markov
import CoulombR12.Start.Proposition

/-! Pointwise domination of the actual rank sums at time zero, before imposing the rank thresholds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankStart
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial
variable {n k : ℕ} {a T b s D Z σ : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {P : GroupSystem n} {u : Graph.Settings} {r : Coordinates.Range}
  {J : Set PhasePoint} {E : Set (State n)} {hn : 3 ≤ n}
set_option synthInstance.maxSize 8192

def entry (F : FlowData a T) (u : Graph.Settings) (D Z : ℝ)
    (hn : 3 ≤ n) {P : GroupSystem n} (hc : P.cls = fun _ => 0) (g : ℕ) :=
  Graph.rank (background F) u D Z hn (Sync.labels hn hc) g 0

theorem paid_rank (h : Launch F u P)
    (good : Start.Good (original F.extended) n u.A b σ (Start.snap P))
    (hz : u.ζ ≤ Opening.rate) (m : MeasurableSet J) (p : paid F n u.ψ J)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log n) (all : ∀ i, Start.snap P i ∈ J)
    (k : ℕ) (D Z : ℝ) (hn : 3 ≤ n) (c : P.cls = fun _ => 0) :
    StartSeries.Paid (bothKernel m p u.ap nl l) k (Start.snap P) (entry F u D Z hn c) := by
  let f := Sync.labels hn c
  let w := Graph.sums (background F) u f 0
  let a := Graph.stamps (background F) u hn f 0
  let V := Graph.flags (background F) u.ψ f
  have o : (0:ℝ) ∈ Icc 0 P.t₁ := left_mem_Icc.mpr (h.setup.h0 ▸ P.ht)
  have eq : Exact F u (Start.snap P) w := h.exact_values hn c
  have pos (j) : 0 ≤ w j := (h.setup.total_pos _ _ (f j) o).le
  have nn (j i) : 0 ≤ a j i := measureReal_nonneg
  have sum (j) : ∑ i, a j i = w j :=
    h.setup.sum_stamps (background F) u (f j) o (by exact_mod_cast hn : 3 ≤ (n:ℝ))
  have z := degree eq h.only good
  have flags : ∀ j ∈ V, (n:ℝ)^Start.heavy ≤ w j := h.heavy_flag hn c
  have d := both_paid m p nl l h.regular all eq
  intro g hg
  exact (ENNReal.ofReal_le_ofReal
    (Opening.uniform nl.le hz pos nn sum z flags hg ⊤ D Z)).trans
    (Opening.envelope_le (Nat.cast_nonneg _) pos d k)

end
end CoulombR12.RankStart
