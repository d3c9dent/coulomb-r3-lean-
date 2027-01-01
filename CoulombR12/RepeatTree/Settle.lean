import CoulombR12.RepeatTree.Stage

/-! Tree payment and all measurable restrictions follow from the stopped alarm. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}

def price (w : Coordinates.Range) (n : ℕ) :=
  ENNReal.ofReal ((n:ℝ)^(cost w - (1-3*w.p.sigma)))

variable (st : Stage F w A hn hc β η k e f I₀ (graphOf a₀) i j u)
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (size : Pruning.SmallTrees w D Z (lim w.g k η) n)
    (c : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none) (r₀ : Terms w A η d)
include tr st δ₀ term size c cut r₀

theorem settle :
    Test F A hn hc (graphOf a₀) i j u ∧ s(i,u) ∈ keptSet a₀ ∧
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc ≤ price w n := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have y := Stage.debt tr st r₀
  have ht := Stage.high tr st
  have b := ht.trans (Incidence.physical tr _)
  have r : 1 + w.δ' + cost w < (1-3*w.p.sigma) + 7/10 := by
    have v := r₀.loss
    norm_num [α₀] at v
    linarith [w.hu,(VelocityTest.high_sigma w.p).1]
  obtain ⟨k₀,s⟩ := Repeated.retained tr c cut st.gr δ₀ term size y st.two b
    r₀.space (VelocityTest.high_sigma w.p).1.le r
  refine ⟨⟨floor_of_debt tr (y.trans r₀.loss),?_,?_,?_⟩,k₀,Repeated.single tr c y k₀ ht⟩
  · exact (Real.rpow_lt_rpow_of_exponent_lt nn
      (show 1-h₀ < 1-3*w.p.sigma by linarith [r₀.heavy])).trans_le ht
  · intro z m v ne h
    by_contra a
    unfold Primitive.high at h
    rw [tr.setup.size] at h
    exact h.not_ge (Repeated.incident tr st.gr m ne a r₀.upper s)
  rw [←st.start,name,labels_inverse]
  exact st.alarm.2.2.2

end
end CoulombR12.RepeatTree
