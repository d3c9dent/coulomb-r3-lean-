import CoulombR12.CyclePair.Rates
import CoulombR12.TwoWeights.Seed

/-! The exact maximum with lower cutoff one and all three inverse bounds for the tested one-pair entry, without rounding the largest weight or removing an edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CycleReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}
open CoulombR12.Tree (μ₀)
variable {q μ γ : ℝ} {U : Returns.Force T}

open Sync PinMoment Repeat Passages Passages.Angles
open TreeVolume (label)
open Seeds (graphOf)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move
open Returns (Weights Threshold)
open Comparison (monitor)
open Monitor (Observation)


open PairStage (Entry)
open CyclePair (mass charge)
open Flight (adjusted)
open VelocityTest (Two)
variable {k : ℕ} {σ D Z d η : ℝ} {A₀ : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {F : FlowData a σ} {a₀ : Specification.Route w H}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m : ℕ} {c d₁ D₁ : ℝ} {X : Set (State n)}
    {obs : Observation F w A₀ D Z Λ (monitor F S c d₁ D₁ m n) β X}
    (caps : 4*w.α < min A₀.κ (10*A₀.a)) (ep : 0 < η)
    (z : Entry obs ε η k a₀) (cut : a₀.cut = none) (big : w.ζ < μ₁)

def bill (w : Coordinates.Range) (A : Graph.Settings) := TwoWeights.loss w + A.ψ

lemma debt (w : Coordinates.Range) (A : Graph.Settings) : PairStage.debt w A ≤ bill w A := by
  unfold PairStage.debt bill
  linarith only [w.ha,A.pp,TwoWeights.allowance w]

def atTopEdge (g : Sym2 (Fin n) → ℝ) (J : Full n) (x : ℝ) :=
  0 ≤ x ∧ Binned.Small J g x ∧ (x = 0 ∨ ∃ j ∈ J.edgeSet, (n:ℝ)^x ≤ g j)

theorem maximum : ∃ x, atTopEdge (mass F A₀ obs.hn (obs.hc z.x)) (graphOf a₀) x := by
  let g := mass F A₀ obs.hn (obs.hc z.x)
  have nn := obs.hn
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ne : (Reduction.edges (graphOf a₀)).Nonempty :=
    ⟨_,(Set.Finite.mem_toFinset _).mpr z.st.mem⟩
  obtain ⟨j,m,h⟩ := Finset.exists_max_image _ g ne
  have u : ∀ i ∈ (graphOf a₀).edgeSet, g i ≤ g j :=
    fun i hi => h i ((Set.Finite.mem_toFinset _).mpr hi)
  by_cases small : g j ≤ 1
  · exact ⟨0,le_rfl,fun i hi => (u i hi).trans (by simpa using small),Or.inl rfl⟩
  have jp := lt_of_not_ge small
  let x := Real.logb (n:ℝ) (g j)
  have pe : (n:ℝ)^x = g j :=
    Real.rpow_logb (zero_lt_one.trans np) np.ne' (zero_lt_one.trans jp)
  have xp : 0 ≤ x := le_of_not_gt (fun k => jp.not_ge
    (pe.ge.trans (Real.rpow_le_one_of_one_le_of_nonpos np.le k.le)))
  exact ⟨x,xp,fun i hi => (u i hi).trans_eq pe.symm,
    Or.inr ⟨j,(Set.Finite.mem_toFinset _).mp m,pe.le⟩⟩

include caps ep cut big in
theorem inverse (top : atTopEdge (mass F A₀ obs.hn (obs.hc z.x)) (graphOf a₀) x) :
    charge F A₀ a₀ obs.hn (obs.hc z.x) ≤ power n (bill w A₀) ∧
    (μ₁ ≤ x → charge F A₀ a₀ obs.hn (obs.hc z.x) ≤ power n (-x+bill w A₀)) ∧
    (Two (graphOf a₀) (mass F A₀ obs.hn (obs.hc z.x)) ((n:ℝ)^μ₁) →
      charge F A₀ a₀ obs.hn (obs.hc z.x) ≤ power n (-x-μ₁+bill w A₀)) := by
  have tr := obs.first z.x
  have loss := (z.st.budget tr ep caps).trans (debt w A₀)
  have mp := IntervalChord.scale.1
  have exists_top : μ₁ ≤ x → ∃ j ∈ (graphOf a₀).edgeSet,
      (n:ℝ)^x ≤ mass F A₀ obs.hn (obs.hc z.x) j := fun high =>
    top.2.2.resolve_left (ne_of_gt (mp.trans_le high))
  refine ⟨CyclePair.basic tr z.co loss,fun hi => ?_,fun two => ?_⟩
  · obtain ⟨j,m,p⟩ := exists_top hi
    rw [show -x+bill w A₀ = bill w A₀-x by ring]
    exact CyclePair.one tr caps z.co cut loss (big.trans_le hi) m p
  have nn := obs.hn
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨f,u,_,l⟩ := two.other (VelocityTest.name z.e)
  have hi : μ₁ ≤ x := le_of_not_gt fun t =>
    (Real.rpow_lt_rpow_of_exponent_lt np t).not_ge (l.trans (top.2.1 _ u))
  obtain ⟨j,m,p⟩ := exists_top hi
  rw [show -x-μ₁+bill w A₀ = bill w A₀-(x+μ₁) by ring]
  exact CyclePair.two tr caps z.co cut loss big hi m p two

end
end CoulombR12.CycleReturns
