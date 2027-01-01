import CoulombR12.Initial.Clear
import CoulombR12.Start.Dominates
import CoulombR12.Leaves.Price

/-! The actual zero-time graph entries, read directly from the original
phases. The labels on the diagonal can be arbitrary. -/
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


def amount (F : FlowData a T) (u : Graph.Settings) (N : ℝ) (x z : PhasePoint) :=
  if mark (background F) N u.ψ x z then N^(Graph.inflation (background F) u.ψ) / speed N x z
  else Start.weight (original F.extended) N u.A (x-z)

theorem amount_symm (F : FlowData a T) (u : Graph.Settings) (N : ℝ) (x z : PhasePoint) :
    amount F u N x z = amount F u N z x := by
  unfold amount
  rw [flip_mark _ _ _ x z,flip_speed N x z,← neg_sub z x,Start.weight_neg]

def Exact (F : FlowData a T) (u : Graph.Settings) (y : State n) (w : Sym2 (Fin n) → ℝ) :=
  ∀ i j, i ≠ j → w s(i,j) = amount F u n (y i) (y j)

theorem Launch.local_value (H : Launch F r₀ P) (e : LocalEdge P) :
    Graph.total (background F) r₀ e 0 = amount F r₀ n (Start.snap P e.left) (Start.snap P e.right) := by
  have t : marked (background F) r₀.ψ e ↔
      mark (background F) n r₀.ψ (Start.snap P e.left) (Start.snap P e.right) := by
    rw [← H.count]; rfl
  rw [Graph.total,amount,← t,no_raise _ _ H.setup,Graph.realMass,H.entry,Graph.budget,
    ← initial_speed,H.count]
  rfl

theorem Launch.exact_values (H : Launch F r₀ P) (hn : 3 ≤ n) (c : P.cls = fun _ => 0) :
    Exact F r₀ (Start.snap P) (Graph.sums (background F) r₀ (Sync.labels hn c) 0) := by
  intro i j d
  rw [Graph.sums,H.local_value]
  have a := Sync.labels_spec hn c s(i,j) (by simpa using d)
  rcases Sym2.eq_iff.mp a with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v]
  · rw [u,v,amount_symm]

theorem Launch.heavy_flag (H : Launch F r₀ P) (hn : 3 ≤ n) (c : P.cls = fun _ => 0)
    (j : Sym2 (Fin n)) (h : j ∈ Graph.flags (background F) r₀.ψ (Sync.labels hn c)) :
    (n:ℝ)^Start.heavy ≤ Graph.sums (background F) r₀ (Sync.labels hn c) 0 j := by
  let e := Sync.labels hn c j
  have tag := (Finset.mem_filter.mp h).2.2
  rw [Graph.sums,Graph.total,ite_eq_left tag,Graph.budget,H.count]
  have a : 1 ≤ (n:ℝ) := by rw [← H.count]; exact H.lng.le
  have b : 0 ≤ Graph.inflation (background F) r₀.ψ := by
    have p := r₀.pp
    unfold Graph.inflation; positivity
  have u : e.initialScale ≤ 1 := min_le_left ..
  exact (Real.rpow_le_rpow_of_exponent_le a (show Start.heavy ≤ Graph.inflation (background F)
    r₀.ψ by unfold Start.heavy; linarith)).trans (le_div_self (by positivity) (H.setup.pos e) u)
end
end CoulombR12.Initial
