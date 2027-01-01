import CoulombR12.Primitive.Reach

/-! Absorb a logarithmic number of transfers and all bridge translations at once. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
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
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
open PinMoment
variable {Y₀ : ℝ} {k : ℕ} (eq : b.B = Window.canonical F.toDensity)

def Fine (l : Level) (F : FlowData a T) (r₁ : Coordinates.Range)
    (M K L N ε : ℝ) :=
  ∀ R D : ℝ, 0 ≤ R → R ≤ K*Real.log N → 0 ≤ D → D ≤ L*price l N →
    4*budget l F r₁ M R D N ≤ ε

theorem fine (l : Level) (F : FlowData a T) (r₁ : Coordinates.Range)
    (M : ℝ) (kp : 0 ≤ K) (lp : 0 ≤ L) (t : ρ < l.loss) :
    ∀ᶠ n : ℕ in atTop, Fine l F r₁ M K L n ((n:ℝ)^(-ρ)) := by
  let P := Real.exp ((1+F.C)*(M+2))
  let m : ℝ := 2+2*bulkK0 r₁.β
  let z := 4*P*(2*(K+1)*m+K*(4*L))
  have mp : 0 ≤ m := by unfold m; positivity
  have pp : 0 < P := Real.exp_pos _
  have zp : 0 ≤ z := by unfold z; positivity
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (Route.absorb z 1 zp (neg_lt_neg t))] with n n₃ v R D rn rg dn dg
  have y := (one_lt_log_of_three_le (show 3 ≤ (n:ℝ) by exact_mod_cast n₃)).le
  have yn := zero_le_one.trans y
  have pn := price_nn (n:=n) l
  rw [Real.rpow_one] at v
  refine le_trans ?_ v
  change 4*(P*(2*(R+1)*(m*price l n)+R*(4*D))) ≤ z*Real.log n*price l n
  calc
    _ ≤ 4*(P*(2*(K*Real.log n+Real.log n)*(m*price l n)+
        K*Real.log n*(4*(L*price l n)))) := by gcongr
    _ = _ := by unfold z; ring

theorem both (F : FlowData a T) (r₁ : Coordinates.Range) (M : ℝ)
    (kp : 0 ≤ K) (lp : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, Fine full F r₁ M K L n (error n) ∧
      Fine reduced F r₁ M K L n (Route.coarse n) :=
  (fine full F r₁ M kp lp (by norm_num [full] : (0.1:ℝ) < full.loss)).and
    (fine reduced F r₁ M kp lp
      (by norm_num [reduced,Monitor.h₀,Route.h₀] : Route.h₀/4 < reduced.loss))

end
end CoulombR12.Primitive
