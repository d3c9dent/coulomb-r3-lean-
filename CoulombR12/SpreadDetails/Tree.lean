import CoulombR12.CycleLarge.Cases

/-! Extract the two retained edge payments for the actual measured tree. The exponent of the first edge is the exact exponent of a maximizer in the enlargement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpreadDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open TreeVolume (label)
open Seeds (graphOf)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
open Returns (Weights Threshold)
open Comparison (monitor)
open Monitor (Observation)
open CoulombR12.Tree (μ₁)
open SimpleGraph
open CycleBill (Point)
open CycleGuide (Light)
open CycleInvoice (Price alpha beta tax)
open VelocityTest (keptSet Two)
open Spread (retained_of_ne)
open CycleTree (At eq_at le_at at_le top runner debt available eligible expo big)
open CycleActual (leg)
open Passages.Individual (Isolated)
open CycleLarge
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ δ : ℝ} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {a₀ : Specification.Route w H} {C : ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (caps : 4*w.α < min A.κ (10*A.a))
    (x₁ : Point obs cal d M ε v η k b a₀)
    (pol : Policy w θ v η τ)
    (force : ForceGap.Uniform F w A τ n) (sm : OtherLarge.Small F.base w A τ n)
    {f₁ : Sym2 (Fin n)}

def rankCut (x : Point obs cal d M ε v η k b a₀) :=
  a₀.cut = none ∨ ∃ j ∈ (graphOf a₀).edgeSet, Spread.removed a₀ = some j ∧
    ¬ Isolated F.base (leg x j) A.ε

include pay caps pol force sm in
theorem one_kept (rk : graphNullity (graphOf a₀).coe ≤ 1)
    (ad : rankCut x₁) (m : f₁ ∈ (graphOf a₀).edgeSet) (biggest : Light x₁ (At x₁ f₁)) :
    ∃ j ∈ keptSet a₀, x₁.wt f₁ ≤ x₁.wt j := by
  rcases ad with miss|⟨l,h,cut,s⟩
  · exact CycleTree.domination x₁ rk miss m
  have ne : f₁ ≠ l := by
    rintro rfl
    have p := CycleLarge.weak pay caps pol.ep x₁ h s
    apply s
    apply CycleLarge.isolated pay x₁ pol force sm h
    intro f k _
    exact (biggest _ k).trans_lt (by
      rw [eq_at]
      exact p.trans (Real.rpow_lt_rpow_of_exponent_lt (big obs.hn)
        (by linarith only [pol.lam,scale.1,scale.2.1])))
  exact ⟨f₁,retained_of_ne rk h (CycleTree.off x₁ cut) m ne,le_rfl⟩

include pay caps pol force sm in
theorem rank_one (rk : graphNullity (graphOf a₀).coe ≤ 1) (ad : rankCut x₁) :
    ∃ j ∈ (graphOf a₀).edgeSet, Light x₁ (At x₁ j) ∧
      x₁.cost ≤ power n (-(At x₁ j + beta x₁)) := by
  obtain ⟨j,m,s⟩ := top x₁
  obtain ⟨f,u,b⟩ := one_kept pay caps x₁ pol force sm rk ad m s
  exact ⟨j,m,s,CycleTree.one_price caps pol.ep x₁ rk u ((eq_at x₁ j).le.trans b)⟩

include caps pol in
theorem rank_many (cut : LightCut x₁) (tw : Two (graphOf a₀) x₁.wt ((n:ℝ)^μ₁)) :
    ∃ j ∈ (graphOf a₀).edgeSet, Light x₁ (At x₁ j) ∧
      x₁.cost ≤ power n (-(At x₁ j + μ₁ - debt w)) := by
  obtain ⟨j,m,s⟩ := top x₁
  obtain ⟨l,a,_,h⟩ := tw.other j
  have t : μ₁ ≤ At x₁ j := expo obs.hn (h.trans (s l a))
  have p := (eq_at x₁ j).le
  have u := survives x₁ cut m ((Real.rpow_le_rpow_of_exponent_le (big obs.hn).le t).trans p)
  have c₁ : Scales.maximum w < μ₁ :=
    (limits pol).1.trans (by linarith only [scale.1,scale.2.1])
  obtain ⟨f,o,b⟩ := CycleTree.prefer x₁ (c₁.trans_le t) u p
  obtain ⟨g,r,ne,d⟩ := tw.other f
  obtain ⟨e,y,z,w'⟩ := CycleTree.alternate x₁ c₁ (survives x₁ cut r d) ne d
  exact ⟨j,m,s,CycleTree.double caps pol.ep x₁ o b y z w' (CycleTree.budget caps pol.ep x₁)⟩

end
end CoulombR12.SpreadDetails
