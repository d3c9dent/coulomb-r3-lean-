import CoulombR12.Scales.Floor
import CoulombR12.Start.Proposition
import CoulombR12.Launch.First
import CoulombR3.Section3.StopTrigger

/-! The common monitoring event. Weight relations are arguments in
the tests that also have a strict version at an endpoint. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}


def quant (F : FlowData a T) (u : Graph.Settings) (l : Sym2 (Fin n) → LocalEdge P)
    (s : ℝ) (j : Sym2 (Fin n)) (p : ℝ) :=
  if marked (background F) u.ψ (l j) then T*p else edgeQ (l j) T u.Tbar u.A s p

def loopAt (rel : ℝ → ℝ → Prop) (F : FlowData a T) (r : Coordinates.Range)
    (u : Graph.Settings) (l : Sym2 (Fin n) → LocalEdge P) (i j : ℕ) (s : ℝ) :=
  Test rel ⊤ (quant F u l s) (Graph.sums (background F) u l s) (Sync.size r.g (Scales.hi r i j))
    ((n:ℝ)^(-Scales.lo r i j)) ((n:ℝ)^(Scales.hi r i j)) ((n:ℝ)^(-(2*Scales.lo r i j)))

def loops (rel : ℝ → ℝ → Prop) (F : FlowData a T) (r : Coordinates.Range)
    (u : Graph.Settings) (l : Sym2 (Fin n) → LocalEdge P) (s : ℝ) :=
  ∃ i ∈ Finset.range (r.g+1), ∃ j ∈ Finset.range r.J, loopAt rel F r u l i j s

def h₀ : ℝ := 1 / 10^5
def α₀ : ℝ := 5 / 10^31

def tree (rel : ℝ → ℝ → Prop) (F : FlowData a T) (u : Graph.Settings)
    (l : Sym2 (Fin n) → LocalEdge P) (i : Fin n) (t : ℝ) :=
  ∃ H : (⊤ : SimpleGraph (Fin n)).Subgraph, H.Connected ∧ H.coe.IsAcyclic ∧
    H.edgeSet.ncard ≤ 302 ∧ i ∈ H.verts ∧ ∃ j ∈ H.edgeSet,
      rel (P.N^(1-h₀)) (Graph.realMass (background F) u (l j) t) ∧
        ∀ k ∈ H.edgeSet, k ≠ j → marked (background F) u.ψ (l k) ∨
          rel (P.N^(-2*α₀)) (Graph.realMass (background F) u (l k) t)

structure Targets where
  K : Set PhasePoint
  L : ℝ
  d : ℝ
  D : ℝ
  pieces : ℕ

def launching (F : FlowData a T) (u : Graph.Settings) (w : Targets)
    (l : Sym2 (Fin n) → LocalEdge P) (x : Free n) (s : ℝ) :=
  ∃ i, s ∈ LaunchTest.stops F.toDensity w.K w.L w.d w.D w.pieces
    (LaunchTest.fine n) (LaunchTest.coarse n) (LaunchTest.tolerance n)
    (LaunchTest.actual F.origin.2 i x) {t | tree (· ≤ ·) F u l i t}

def fires (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (D Z : ℝ) (Λ : Finset ℝ) (w : Targets) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (x : Free n) (s : ℝ) :=
  Graph.cross r (background F) u D Z hn (labels hn hc) s ∨
  localHit r T u.Tbar u.A P s ∨
  loops (· ≤ ·) F r u (labels hn hc) s ∨
  (∃ e : LocalEdge P, occurs (background F) u.Tbar u.A u.ψ u.ε Λ e s) ∨
  launching F u w (labels hn hc) x s

variable {w : Targets}

theorem no_zero (init : Initial.InitialBounds F r₁ u b P) (floor : Scales.Floor r₁ b) :
    ¬fires F r₁ u D Z Λ w hn hc x 0 := by
  rintro (g|p|⟨i,hi,j,hj,v⟩|⟨e,v⟩|⟨i,v⟩)
  · exact init.ranks _ _ hn hc g
  · exact init.local_tests p
  · have d := floor i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) j (Finset.mem_range.mp hj)
    exact init.cycle hn hc (Scales.lo r₁ i j) (Scales.hi r₁ i j) d.1 d.2 _ _ _ v
  · exact init.tests Λ e v
  · rcases v with m|⟨_,m⟩ <;> exact (init.launch_test _ _ _ _ _ _ _).not_ge m

theorem first_pos (init : Initial.InitialBounds F r₁ u b P) (floor : Scales.Floor r₁ b)
    (hs : Stop.First (fires F r₁ u D Z Λ w hn hc x) T s) : 0 < s := by
  refine hs.mem.1.lt_of_ne fun z => ?_
  subst s
  exact hs.hit.elim (F.ha.trans_le F.haT).ne (no_zero init floor)

end
end CoulombR12.Monitor
