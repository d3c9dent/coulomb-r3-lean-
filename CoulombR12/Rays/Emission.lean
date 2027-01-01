import CoulombR12.Rays.Reverse

/-! Kepler forces on measured physical hard edges of a stopped sample. Only the central measurement condition and its original signed date range are left to the choice of measurement times. -/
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
variable {C₇ : ℝ} {Z₁ : KeplerSolution}

structure Ready (F : FlowData a T) (A : Calibration F.base) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (Λ : Finset ℝ) (M C : ℝ) (n : ℕ) : Prop where
  small : 100*u₀.ψ ≤ 1/3
  tol : A.tol ≤ u₀.ε
  limit : M ≤ (n:ℝ)^((1/2:ℝ)-1/3000)
  dates : Marks.Jump A Λ u₀.ψ n
  sizes : Radius F A r₁ u₀ n
  use : Impact F A r₁ u₀ (A.C*(1+M)) C n

theorem ready (F : FlowData a T) (A : Calibration F.base) (r₁ : Coordinates.Range)
    (u₀ : Graph.Settings) (supply : A.Supply.{0} r₁.β) (bt : u₀.Tbar ≤ 1)
    (sm : 100*u₀.ψ ≤ 1/3) (eps : A.tol ≤ u₀.ε)
    (pos : ∀ x ∈ Λ, 0 < x) (m : 0 ≤ M) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Ready F A r₁ u₀ Λ M C n := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [impulse F r₁ u₀ supply bt
    (mul_nonneg A.Cp.le (add_nonneg zero_le_one m))] with C h
  filter_upwards [t.eventually ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 1/2-1/3000)).eventually_ge_atTop M),
    t.eventually (Marks.jump_list A u₀.pp pos),radii F A r₁ u₀,h] with n a b c d
  exact ⟨sm,eps,a,b,c,d⟩

include h facts strong in
theorem emit (plan : Ready F A r₁ u₀ Λ M C n)
    (time : t ∈ Icc (-u₀.Tbar) B.t₁) (m : central e M t)
    (eq : s(e.left,e.right) = s(i,j)) :
    Impulse B a T C i j (Kick.token B i j t) ∧
      Kick.speed (n:ℝ) (Kick.token B i j t) = e.hatQ t := by
  have gt := max_le time.2 h.pos.le
  have z := h.setup.size
  have s := secondary h facts strong plan.small plan.tol (by rw [z]; exact plan.dates)
  have k := (facts.edges e strong).1
  have d := early k m (plan.sizes h.orbit facts _ strong) (by rw [z]; exact plan.limit)
  refine ⟨orient (plan.use h.orbit facts e strong s t time d (bound k m gt)) eq,?_⟩
  rw [←z]
  exact oriented_speed eq gt

end
end CoulombR12.Rays
