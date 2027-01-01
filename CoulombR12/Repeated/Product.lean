import CoulombR12.Repeated.Alarm

/-! Excluding a second large retained edge by the small tree estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Repeated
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

theorem separate {g : Sym2 (Fin n) → ℝ}
    (nn : 1 < (n:ℝ)) (p : ∀ j, 0 < g j)
    (u : Stop.Trees g m ((n:ℝ)^(1+w.δ'))) (r : (graphOf a₀).edgeSet.ncard ≤ m)
    (paid : Reduction.loss n g (graphOf a₀) ≤ δ)
    (h : e₁ ∈ keptSet a₀) (q : e₂ ∈ keptSet a₀)
    (y : (n:ℝ)^χ ≤ g e₁) (b : (n:ℝ)^M ≤ g e₂)
    (room : 1+w.δ'+δ < χ+M) : e₁ = e₂ := by
  by_contra z
  have np := zero_lt_one.trans nn
  have y₂ : (n:ℝ)^(χ+M) ≤ ∏ j ∈ ({e₁,e₂} : Finset _), g j := by
    rw [Real.rpow_add np,Finset.prod_insert (by simpa using z),Finset.prod_singleton]
    exact mul_le_mul y b (by positivity) (p _).le
  have sub : ({e₁,e₂} : Finset _) ⊆ keptSet a₀ :=
    Finset.insert_subset h (Finset.singleton_subset_iff.mpr q)
  have a := VelocityTest.sub_product nn p sub Finset.inter_subset_right y₂ paid
  rw [Finset.prod_inv_distrib] at a
  have d := inv_anti₀ (Finset.prod_pos fun j _ => p j) (Flight.upper_tree a₀ u r)
  rw [←Real.rpow_neg np.le] at d
  exact (Real.rpow_lt_rpow_of_exponent_lt nn
    (show δ-(χ+M) < -(1+w.δ') by linarith)).not_ge (d.trans a)

include tr in
lemma loss (J : Full n) :
    Reduction.loss n (Graph.sums F.base A (labels hn hc) B.t₁) J ≤
      Reduction.loss n (Flight.adjusted F A (labels hn hc)) J := by
  apply Finset.sum_le_sum
  intro j _
  have p : 0 < Flight.adjusted F A (labels hn hc) j := by
    unfold Flight.adjusted
    split
    · next y => exact zero_lt_one.trans_le (Flight.peak tr.setup.toSetup _ y)
    exact (tr.setup.toSetup.omega F.base A _).pos
  exact max_le_max le_rfl (neg_le_neg (div_le_div_of_nonneg_right
    (Real.log_le_log p (Flight.along tr j).2)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))))

end
end CoulombR12.Repeated
