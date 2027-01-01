import CoulombR12.Binned.Payment

/-! The bin and the second endpoint are fixed before the outer graph and its orientation are chosen. -/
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



open VelocityTest (Row Two countM radExp sqrt_scale)
open Flight (adjusted)

structure Stage (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (hn : 3 ≤ n) (hc : B.cls = fun _ => 0) (β η ρ h θ M : ℝ) (k : ℕ)
    (e f : LocalEdge B) (J J₀ : Full n) : Prop where
  hit : Pair F w A e f ρ h
  gr : Seeds.Grown w F.base A β η k (labels hn hc) J J₀
  first : name e ∈ J.edgeSet
  second : name f ∈ J.edgeSet
  base : Reduction.loss n (adjusted F A (labels hn hc)) J ≤ 0
  floor : 3/10 ≤ M
  hi : Small J₀ (Graph.values F.base A (labels hn hc)) M ∨ 1 ≤ M
  peak : ∃ j ∈ J₀.edgeSet, (n:ℝ)^(M-θ) ≤ Graph.values F.base A (labels hn hc) j

variable {θ : ℝ} (row : Row w.p ρ h) (small : 100*A.ψ < h)
    (st : Stage F w A hn hc β η ρ h θ M k e f J J₀)

include st
lemma Stage.left : e.left ∈ J₀.verts :=
  st.gr.done.2.2.1.1 (J.edge_vert (show J.Adj e.left e.right from st.first))
lemma Stage.right : e.right ∈ J₀.verts :=
  st.gr.done.2.2.1.1 (J.edge_vert (show J.Adj e.left e.right from st.first).symm)

include tr row small c cut caps ep in
theorem settle (eq : J₀ = graphOf a₀) (up : θ ≤ 1/10) (lt : η ≤ 3/10) :
    MarkCost.Strong F A a₀ (3/10) hn hc ∧
    Reduction.loss n (adjusted F A (labels hn hc)) (graphOf a₀) ≤ extra w ∧
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc ≤
      ENNReal.ofReal ((n:ℝ)^(extra w - (M-θ+h))) ∧
    (1 ≤ M ∨ (Light F A B (graphOf a₀) M ∧
      ∃ Q, Near w F e Q ∧ Q ≤ (n:ℝ)^radExp M ρ)) := by
  subst J₀
  obtain ⟨hit,gr,u,z,base,lv,hi,r,y,q⟩ := st
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have l := gr.done.2.2.1
  have two := (test_edges tr row hit small u z).1
  have d := debt tr caps ep gr base
  rw [zero_add] at d
  refine ⟨marked tr gr row hit small u z,d,earned tr caps c cut (M:=M-θ) row.hp (Row_large row).1
    (by linarith [row.cap]) y (q.trans (Incidence.physical tr _)) (two.extend l) d,?_⟩
  rcases hi with s|s
  · obtain ⟨_,Q,near,v⟩ := hit
    refine .inr ⟨all_incident tr gr (lt.trans lv) s,Q,near,
      sqrt_scale (zero_lt_one.trans nn) ?_⟩
    rw [tr.setup.size,←own F A hn hc e,←own F A hn hc f] at v
    rcases v with g|g
    · exact g.2.trans (s _ (Subgraph.edgeSet_mono l z))
    exact g.1.trans (s _ (Subgraph.edgeSet_mono l u))
  exact .inl s

end
end CoulombR12.Binned
