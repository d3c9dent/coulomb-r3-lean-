import CoulombR12.Rays.Pulses
import CoulombR12.Marks.Endpoint

/-! A retained physical hard edge is unmarked. Its secondary peak obeys the full endpoint test, including at the first possible positive lag. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rays
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)

include facts h in
lemma lower (e : LocalEdge B) : B.N^(-(1/3:ℝ)) ≤ e.initialScale :=
  (localPair_trace_of_bulk (B:=F.base) (S:=trial F.extended n)
    (ω:=x.val) (s:=B.t₁) (β:=r₁.β) (G:=bulkStrongGraph B T u₀.A r₁.β) h.orbit hn u₀.ap facts.groups e.property.2.2 (left_mem_Icc.mpr h.pos.le)).1

include h facts strong

lemma large (sm : 100*u₀.ψ ≤ 1/3) :
    B.N^(100*u₀.ψ) < e.initialScale * Marks.weight e T u₀.Tbar u₀.A := by
  have a : 1 < B.N := by linarith [h.setup.n₃]
  have m := Real.rpow_lt_rpow_of_exponent_lt a
    (show 100*u₀.ψ < -(1/3:ℝ)+7/10 by linarith)
  rw [Real.rpow_add B.hN] at m
  exact m.trans_le (mul_le_mul (lower h facts e) (le_of_lt strong)
    (Real.rpow_pos_of_pos B.hN _).le (h.setup.toSetup.pos e).le)

lemma unmarked (sm : 100*u₀.ψ ≤ 1/3) :
    ¬Marks.marked F.base u₀.ψ e := fun m =>
  (large h facts strong sm).not_ge (h.past.tests.marked_bound m).1

theorem secondary (sm : 100*u₀.ψ ≤ 1/3) (eps : A.tol ≤ u₀.ε)
    (p : Marks.Jump A Λ u₀.ψ B.N) :
    Angles.secondary e (cell T F.C) ≤ 1 := by
  have a := facts.edges e strong
  have iso : Individual.Isolated F.base e u₀.ε :=
    le_trans a.2.1 (mul_le_mul_of_nonneg_right eps (h.setup.toSetup.pos _).le)
  have m := h.past.tests.unmarked (S:=trial F.extended n) (w:=x.val)
    h.orbit iso (unmarked h facts strong sm) a.1 p
  have r := Real.rpow_le_rpow_of_exponent_le p.one
    (show u₀.ψ/2 ≤ 100*u₀.ψ by linarith [u₀.pp])
  exact (m.first (Or.inl (r.trans_lt (large h facts strong sm)))).trans
    (Real.rpow_le_one_of_one_le_of_nonpos p.one (by linarith [u₀.pp]))

end
end CoulombR12.Rays
