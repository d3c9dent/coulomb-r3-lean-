import CoulombR12.Start.Degree

/-! The time-zero cycle exclusion holds for every choice of quantiles,
and hence also for the modified laws on the distinguished edges. -/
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

open SimpleGraph
variable {l : Fin n} {D₀ : SimpleGraph (Fin n)} {x₀ : ℝ}

theorem no_walk (a : Exact F r₀ y w₀) (q : lone F r₀.ψ r₀.A y)
    (g : Start.Good (original F.extended) n r₀.A b₀ σ y) (nl : 1 ≤ (n:ℝ))
    (bb : Start.heavy ≤ b₀) (p : D₀.Walk i j) (hn : 2 ≤ p.length) (nd : p.edges.Nodup)
    (hw : ∀ e ∈ p.edges, (n:ℝ)^b₀ ≤ w₀ e) : False := by
  cases p with
  | nil => simp at hn
  | @cons u v z e t =>
    cases t with
    | nil => simp at hn
    | @cons _ l _ f t =>
      have d : i ≠ l := by intro b; subst l; simp at nd
      refine matching a q g nl bb e.ne.symm f.ne d ?_ ?_
      · rw [Sym2.eq_swap]; exact hw _ (by simp)
      · exact hw _ (by simp)

theorem cycle_zero (a : Exact F r₀ y w₀) (q : lone F r₀.ψ r₀.A y)
    (g : Start.Good (original F.extended) n r₀.A b₀ σ y) (nl : 1 ≤ (n:ℝ))
    (bb : Start.heavy ≤ b₀) (aa : x₀ ≤ 1/100) (l : b₀ ≤ b)
    (D : SimpleGraph (Fin n)) (Y : Sym2 (Fin n) → ℝ → ℝ) (k : ℕ) (ε : ℝ) :
    ¬Sync.Test (· ≤ ·) D Y w₀ k ((n:ℝ)^(-x₀)) ((n:ℝ)^b) ε := by
  rintro ⟨s,loop,_,_,⟨_,w⟩|⟨H,c,_,r,_,w⟩⟩
  · obtain ⟨v,p,h,rfl⟩ := loop
    let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a=b)
    have t := h.three_le_length
    exact no_walk a q g nl bb p (by omega) h.edges_nodup fun e u =>
      (Real.rpow_le_rpow_of_exponent_le nl l).trans (w e (List.mem_toFinset.mpr u))
  · have d := degree a q g _ H (fun e he =>
      (Real.rpow_le_rpow_of_exponent_le nl
        (show Start.heavy ≤ -x₀ by unfold Start.heavy; linarith)).trans (w e he))
    have u := Start.connected_two H.coe c.coe fun v =>
      le_trans (Start.degree_eq _ _ _ _).le (d v)
    omega
end
end CoulombR12.Initial
