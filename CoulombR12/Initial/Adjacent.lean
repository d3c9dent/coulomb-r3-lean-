import CoulombR12.Initial.Clock
import CoulombR12.Initial.Own
import CoulombR12.Leaves.Disjoint

/-! Transfer the ordered-label exclusions to the unordered local edges.
The orientation of either edge is immaterial. -/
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


theorem neighbor_low (F : FlowData a T) (u : Graph.Settings)
    (h : lone F u.ψ u.A (Start.snap P)) (pn : P.N = n)
    (tag : marked (background F) u.ψ e) (a : e.Adj f) :
    ¬ Start.high (original F.extended) n u.A Start.heavy (Start.snap P) f.left f.right := by
  have em : mark (background F) n u.ψ (Start.snap P e.left) (Start.snap P e.right) := by
    rw [← pn]; exact tag
  have rev := (flip_mark ..).mp em
  have ee : e.left < e.right := e.2.1
  have ff : f.left < f.right := f.2.1
  intro pf
  rcases a with ⟨d,b|b|b|b⟩
  · exact (h e.left e.right f.right ee.ne (by omega)
      (fun c => d (Subtype.ext (Prod.ext b c))) em).2 (b.symm ▸ pf)
  · exact (h e.left e.right f.left ee.ne (by omega) (by omega) em).2
      (b.symm ▸ Start.high_symm pf)
  · exact (h e.right e.left f.right ee.ne.symm (by omega) (by omega) rev).2 (b.symm ▸ pf)
  · exact (h e.right e.left f.left ee.ne.symm (by omega)
      (fun c => d (Subtype.ext (Prod.ext c b))) rev).2 (b.symm ▸ Start.high_symm pf)

structure Launch (F : FlowData a T) (u : Graph.Settings) (P : GroupSystem n) : Prop where
  count : P.N = n
  setup : Graph.Setup P
  regular : Start.Regular (original F.extended) (Start.snap P)
  only : lone F u.ψ u.A (Start.snap P)
  small : own F u.ψ u.A (Start.snap P)

namespace Launch
variable (H : Launch F r₀ P)
include H

theorem lng : 1 < P.N := by linarith [H.setup.n₃]

theorem entry (e : LocalEdge P) :
    wt e (background F).T r₀.Tbar r₀.A 0 =
      Start.W (original F.extended) n r₀.A (Start.snap P) s(e.left,e.right) := by
  rw [← H.count]
  exact physical_value _ _ H.setup H.regular e

theorem own_small (tag : marked (background F) r₀.ψ e) :
    e.initialScale * wt e (background F).T r₀.Tbar r₀.A 0 < P.N^(100*r₀.ψ) := by
  rw [H.entry,← initial_speed,H.count]
  exact H.small _ _ e.2.2.2 (by rw [← H.count]; exact tag)

theorem neighbors_small (tag : marked (background F) r₀.ψ e) (a : e.Adj f) :
    wt f (background F).T r₀.Tbar r₀.A 0 < P.N^Start.heavy := by
  rw [H.entry,H.count]
  exact lt_of_not_ge fun q => neighbor_low F r₀ H.only H.count tag a ⟨f.2.2.2,q⟩

theorem small_mark (tag : marked (background F) r₀.ψ e) :
    ¬ large e (background F).T r₀.Tbar r₀.A (P.N^(100*r₀.ψ)) 0 := by
  rintro (h|⟨f,d,h⟩)
  · exact (H.own_small tag).not_ge h
  · exact (H.neighbors_small tag d).not_ge
      ((Real.rpow_le_rpow_of_exponent_le H.lng.le (by unfold Start.heavy; linarith [r₀.pp])).trans h)

end Launch
end
end CoulombR12.Initial
