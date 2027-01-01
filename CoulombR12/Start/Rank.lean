import CoulombR12.Start.Reserve
import CoulombR12.Start.Degree

/-! Strict initial rank inequalities for the R12 law and its actual
time bins. No positivity of the log penalty parameters is needed here. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

open Passages.Individual
variable {P : GroupSystem n} {e f : LocalEdge P} {r₀ : Graph.Settings}

open CoulombR12.Opening
variable {w₀ : Sym2 (Fin n) → ℝ} {h₃ : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {J₀ : Finset (Sym2 (Fin n))} {b₀ σ : ℝ}

variable {r₁ : Coordinates.Range} {δ : ℝ}

theorem rank_zero (H : Launch F r₀ P)
    (hg : Start.Good (original F.extended) n r₀.A b₀ σ (Start.snap P))
    (k : 2 ≤ Opening.rate*r₁.K) (hz : r₀.ζ ≤ Opening.rate)
    (t : Reserve F r₀ r₁.R r₁.δ J (Start.snap P)) (all : ∀ i, Start.snap P i ∈ J)
    (D Z : ℝ) (hn : 3 ≤ n) (c : P.cls = fun _ => 0) :
    ¬Graph.cross r₁ (background F) r₀ D Z hn (Sync.labels hn c) 0 := by
  let f := Sync.labels hn c
  let w := Graph.sums (background F) r₀ f 0
  let l := Graph.stamps (background F) r₀ hn f 0
  let V := Graph.flags (background F) r₀.ψ f
  have o : (0:ℝ) ∈ Icc 0 P.t₁ := left_mem_Icc.mpr (H.setup.h0 ▸ P.ht)
  have eq : Exact F r₀ (Start.snap P) w := H.exact_values hn c
  have pos (j) : 0 ≤ w j := (H.setup.total_pos _ _ (f j) o).le
  have nn (j i) : 0 ≤ l j i := measureReal_nonneg
  have sum (j) : ∑ i, l j i = w j :=
    H.setup.sum_stamps (background F) r₀ (f j) o (by exact_mod_cast hn : 3 ≤ (n:ℝ))
  have z := degree eq H.only hg
  have flags : ∀ j ∈ V, (n:ℝ)^Start.heavy ≤ w j := H.heavy_flag hn c
  have b := t.below H.regular all eq pos
  rintro ⟨g,m,h⟩
  exact b.not_ge (Opening.hit k (r₁.hd'.trans r₁.hu).le t.nl.le hz pos nn sum z flags m ⊤
    (A:=D) (B:=Z) h)
end
end CoulombR12.Initial
