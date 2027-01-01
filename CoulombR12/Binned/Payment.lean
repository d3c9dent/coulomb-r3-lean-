import CoulombR12.Binned.Grid
import CoulombR12.Binned.Earn
import CoulombR3.Section3.SpeedRadius

/-! The two alternatives after enlargement. The finite grid absorbs the endpoint case M ≥ 1. -/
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

def Light (_F : FlowData a T) (A : Graph.Settings) (B : GroupSystem n) (J : Full n) (M : ℝ) :=
  ∀ i ∈ J.verts, ∀ j, i ≠ j → bulkWeight B T A.A i j ≤ (n:ℝ)^M

include tr gr in
lemma all_incident (m : η ≤ M) (s₁ : Small (graphOf a₀) (Graph.values F.base A (labels hn hc)) M) :
    Light F A B (graphOf a₀) M := by
  intro i u j ne
  change bulkWeight B F.base.T A.A i j ≤ _
  rw [Graph.reads tr.setup.toSetup (B:=F.base) tr.first.mem.2 A hn hc i j ne]
  by_cases y : s(i,j) ∈ (graphOf a₀).edgeSet
  · exact s₁ _ y
  have l : Graph.sums F.base A (labels hn hc) B.t₁ s(i,j) ≤ (n:ℝ)^η := by
    by_contra! p
    have a : (⊤ : SimpleGraph (Fin n)).Adj i j := ne
    exact gr.done.2.1 _ (.inl ⟨i,u,j,a,y,p,rfl⟩)
  exact (Incidence.physical tr _).trans (l.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) m))

variable (row : Row w.p ρ h) (hit : Pair F w A e f ρ h) (small : 100*A.ψ < h)
  (u : name e ∈ J.edgeSet) (z : name f ∈ J.edgeSet)
  (base : Reduction.loss n (adjusted F A (labels hn hc)) J ≤ 0)
include tr gr row hit small u z

theorem marked :
    MarkCost.Strong F A a₀ (3/10) hn hc := by
  obtain ⟨_,l,m,y,p⟩ := test_edges tr row hit small u z
  exact ⟨_,Subgraph.edgeSet_mono gr.done.2.2.1 m,y,p.trans (Incidence.physical tr _)⟩

include c cut caps ep base in
theorem payment {θ : ℝ} (hp : 0 < θ) (up : θ ≤ 1/10) (lt : η ≤ 3/10) :
    ∃ i : Fin (countM θ),
      let M := VelocityTest.level i
      3/10 ≤ M ∧
      Restriction.corrected F.base A a₀.q a₀.F (internal a₀) hn hc ≤
        ENNReal.ofReal ((n:ℝ)^(extra w - (M-θ+h))) ∧
      (1 ≤ M ∨ (Light F A B (graphOf a₀) M ∧
        ∃ Q, Near w F e Q ∧ Q ≤ (n:ℝ)^radExp M ρ)) := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have l := gr.done.2.2.1
  obtain ⟨two,j,b,_,p⟩ := test_edges tr row hit small u z
  obtain ⟨i,lv,hi,r,y,q⟩ := grid hp nn
    (D:=graphOf a₀) (f:=Graph.values F.base A (labels hn hc))
    ⟨j,Subgraph.edgeSet_mono l b,p⟩
  have d := debt tr caps ep gr base
  rw [zero_add] at d
  refine ⟨i,lv,earned tr caps c cut (M:=VelocityTest.level i-θ) row.hp (Row_large row).1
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
