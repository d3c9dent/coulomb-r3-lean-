import CoulombR12.IntervalEvent.Charge

/-! Preserve the negative contribution of the charged edge separately in the enlarged graph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalEvent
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
open Passages.Angles (centre duration)
variable {s₁ s₂ : ℝ} {l : ℕ}
open Passages.Individual (Isolated)

structure Duo (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (β η : ℝ) (k : ℕ) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0) (e f : LocalEdge B)
    (I₀ J₀ : Full n) : Prop where
  gr : Seeds.Grown w F.base A β η k (labels hn hc) I₀ J₀
  connected : I₀.Connected
  pair : Reduction.edges I₀ = {name e,name f}
  adj : e.Adj f
  first : name e ∈ J₀.edgeSet
  second : name f ∈ J₀.edgeSet
  enough : (n:ℝ)^(-(6/5):ℝ) ≤ Marks.weight f T A.Tbar A.A

variable (hit : Hit F A p s₁ s₂ e)
  (pair : Duo F w A β η k hn hc e f I₀ J₀)

lemma flip (adj : e.Adj f) : f.Adj e := by
  unfold LocalEdge.Adj at *
  grind

include tr hit in
lemma expand (t : Seeds.Growth w D Z β η k n) (delta : w.δ' ≤ w.p.deltaStar)
    (term : Graph.Terminal w D Z n) (zp : 0 ≤ A.ζ) (m : f ∈ usable F A e) :
    ∃ I₀ J₀, Duo F w A β η k hn hc e f I₀ J₀ := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have big := (Real.one_le_rpow nn.le (by norm_num : (0:ℝ) ≤ 3/10)).trans hit.big
  obtain ⟨u,low⟩ := Finset.mem_filter.mp m
  have adj : e.Adj f := by simpa [LocalEdge.neighbors] using u
  obtain ⟨I,c,h⟩ := local_graph e f adj
  have q : Reduction.edges I = {name e,name f} := h
  have g := fun i => Incidence.physical tr i
  have top := big.trans ((Binned.own F A hn hc e).symm.le.trans (g _))
  have small := low.trans ((Binned.own F A hn hc f).symm.le.trans (g _))
  have z := Binned.two_debt nn q (by norm_num : (0:ℝ) ≤ 6/5)
    ((Real.rpow_le_one_of_one_le_of_nonpos nn.le (by norm_num)).trans top) small (.inl top)
  have s : Reduction.Seed n (Graph.sums F.base A (labels hn hc) B.t₁) k I := by
    refine ⟨c,fun i _ => tr.setup.toSetup.total_pos _ _ _ ⟨tr.pos.le,le_rfl⟩,?_,z⟩
    rw [←card_edges,q];exact (Finset.card_insert_le ..).trans (by simp)
  obtain ⟨J₀,gr⟩ := t ⟨tr.setup.toSetup,⟨tr.pos.le,le_rfl⟩,(tr.endpoint delta term).1⟩
    zp I s
  have sub := Subgraph.edgeSet_mono gr.done.2.2.1
  refine ⟨I,J₀,gr,c,q,adj,sub ?_,sub ?_,low⟩
  all_goals
    apply (Set.Finite.mem_toFinset (Set.toFinite _)).mp
    first | change name e ∈ Reduction.edges I | change name f ∈ Reduction.edges I
    simp [q]

include tr hit pair
lemma other (sm : 100*A.ψ < 3/10) : ¬Marks.marked F.base A.ψ f := by
  intro h
  have v := (tr.past.tests.marked_bound h).2 e (flip pair.adj)
  rw [tr.setup.size] at v
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact (Real.rpow_lt_rpow_of_exponent_lt nn sm).not_ge (hit.big.trans v)

include caps ep in
lemma debt :
    Reduction.loss n (Flight.adjusted F A (labels hn hc)) J₀ ≤
      negContrib n (Flight.adjusted F A (labels hn hc)) (name f) + Binned.extra w := by
  apply Binned.debt tr caps ep pair.gr
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ne := name_ne hn hc pair.adj
  rw [Reduction.loss,pair.pair,Finset.sum_insert (by simpa using ne),Finset.sum_singleton]
  refine add_le_of_nonpos_left (Reduction.neg_le nn le_rfl ?_)
  rw [neg_zero,Real.rpow_zero]
  exact ((Real.one_le_rpow nn.le (by norm_num : (0:ℝ) ≤ 3/10)).trans hit.big).trans
    ((Binned.own F A hn hc e).symm.le.trans (Flight.along tr _).1)

end
end CoulombR12.IntervalEvent
