import CoulombR12.Binned.High

/-! Retention of a first and a distinct second edge down to the uncut threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Binned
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
open VelocityTest (name name_ne)
variable {I J J₀ : Full n}
  (caps : 4*w.α < min A.κ (10*A.a))
  (ep : 0 < η)
open VelocityTest (upEdge downEdge imageEdge keptSet)
open Seeds (Compatible graphOf internal)
open FirstEquality (retained part mem_label mem_retained)
open TreeVolume (label Ed)
open Reduction.Blocks (embedEdge embed_inj)
variable {H : Full n} {a₀ : Specification.Route w H} {e₁ e₂ : Sym2 (Fin n)}
    (c : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (gr : Seeds.Grown w F.base A β η k (labels hn hc) J (graphOf a₀))



include tr c cut
lemma threshold :
    FirstEquality.High a₀.J.coe (part a₀.J a₀.q.tree)
      ((Graph.sums F.base A (labels hn hc) B.t₁ ∘ embedEdge H) ∘ embedEdge a₀.J)
      ((n:ℝ)^(Scales.maximum w)) := by
  have y := high_edges (by linarith [tr.setup.n₃] : 1 ≤ B.N) c.res le_rfl
    (fun e₁ a => by
      change a₀.cut.map (embedEdge a₀.J) = some e₁ at a
      rw [cut] at a;contradiction)
  rw [tr.setup.size] at y
  exact y.part a₀.tree a₀.held.connect

theorem prefer (l : (Scales.maximum w) < χ) (m : e₁ ∈ (graphOf a₀).edgeSet)
    (p : (n:ℝ)^χ ≤ Graph.sums F.base A (labels hn hc) B.t₁ e₁) :
    ∃ f ∈ keptSet a₀, (n:ℝ)^χ ≤ Graph.sums F.base A (labels hn hc) B.t₁ f := by
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨i,u,rfl⟩ := upEdge (a:=a₀) m
  obtain ⟨j,v,z⟩ := Specification.one_high inf_le_left (threshold tr c cut)
    (Real.rpow_lt_rpow_of_exponent_lt np l) u p
  exact ⟨_,downEdge v,z⟩

theorem alternate (l : (Scales.maximum w) < χ) (m : e₁ ∈ (graphOf a₀).edgeSet) (ne : e₁ ≠ e₂)
    (p : (n:ℝ)^χ ≤ Graph.sums F.base A (labels hn hc) B.t₁ e₁) :
    ∃ f ∈ keptSet a₀, (n:ℝ)^χ ≤ Graph.sums F.base A (labels hn hc) B.t₁ f ∧ f ≠ e₂ := by
  by_cases v : e₂ ∈ (graphOf a₀).edgeSet
  · have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    obtain ⟨i,u,rfl⟩ := upEdge (a:=a₀) m
    obtain ⟨o,b,rfl⟩ := upEdge (a:=a₀) v
    obtain ⟨j,y,z,d⟩ := Specification.another_high inf_le_left (threshold tr c cut)
      (Real.rpow_lt_rpow_of_exponent_lt np l) (ne_of_apply_ne (imageEdge a₀) ne) u p
    exact ⟨_,downEdge y,z,fun r => d ((embed_inj H).comp (embed_inj a₀.J) r)⟩
  obtain ⟨j,y,z⟩ := prefer tr c cut l m p
  refine ⟨j,y,z,?_⟩
  rintro rfl
  exact v ((Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp y).2)


end
end CoulombR12.Binned
