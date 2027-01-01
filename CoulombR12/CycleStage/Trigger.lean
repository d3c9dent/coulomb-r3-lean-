import CoulombR12.Returns.Selected
import CoulombR12.CycleStage.Stage

/-! Build the seed and extend it at exactly the alarm on the stopped prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleStage
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Returns.Admissible W F.toDensity)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)
    (dp : 0 < D) (fine : Initial.fineMark A.ψ)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (info₀ : Info obs cal d M ε v η μ₀ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (growth : Seeds.Growth w D Z β η k n)

variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ (PairStage.debt w A) μ₁)
    (growth : Seeds.Growth w D Z β η k n) (tests : Pruning.Tests w β k)
    (zp : 0 ≤ A.ζ)

include tr growth tests zp in
lemma trigger (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (occ : Monitor.loops (· ≤ ·) F w A (labels hn hc) P.t₁) :
    ∃ i j I Y E, Stage F w A β η k hn hc i j I Y E := by
  obtain ⟨i,p,j,q,occ⟩ := occ
  have row := Nat.le_of_lt_succ (Finset.mem_range.mp p)
  have col := Finset.mem_range.mp q
  obtain ⟨ap,ab,_,ak⟩ := Scales.bounds w i j
  have bp := ap.trans ab
  have size := tests.size i row j col
  refine ⟨i,j,?_⟩
  unfold Monitor.loopAt at occ
  obtain ⟨S,cy,h,t,test⟩ := occ
  have num : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  let g := Graph.sums F.base A (labels hn hc) P.t₁
  let m := Sync.size w.g (Scales.hi w i j)
  have build (I : Full n) (c : I.Connected) (sz : I.edgeSet.ncard ≤ m)
      (lo : ∀ e ∈ I.edgeSet, (n:ℝ)^(-Scales.lo w i j) ≤ g e)
      (sub : (↑S : Set _) ⊆ I.edgeSet)
      (one : graphNullity I.coe ≤ 1 → I.edgeSet = ↑S ∧ ∀ e ∈ S, (n:ℝ)^(Scales.hi w i j) ≤ g e) :
      ∃ Y, Stage F w A β η k hn hc i j I Y S := by
    have seed : Reduction.Seed n g k I :=
      ⟨c,fun e p => (Real.rpow_pos_of_pos (zero_lt_one.trans num) _).trans_le (lo _ p),
        sz.trans (size.trans (by omega)),
        Reduction.cycle_loss num ap.le (ak.le.trans (min_le_right ..)) sz lo⟩
    obtain ⟨Y,gr⟩ := growth ⟨tr.setup.toSetup,⟨tr.pos.le,le_rfl⟩,(tr.endpoint delta term).1⟩ zp I seed
    refine ⟨Y,row,col,seed,gr,Specification.cycle_seed_loss num ap (ak.le.trans (min_le_left ..)) sz g lo,
      lo,cy,sub,?_,one,fun _ => t⟩
    have inj : Injective I.hom := fun _ _ h => Subtype.ext h
    obtain ⟨E,u,_⟩ := Spread.pullloop inj cy (by
      intro x y s
      have b : I.Adj x y := sub s
      exact ⟨⟨_,I.edge_vert b⟩,⟨_,I.edge_vert b.symm⟩,b,rfl,rfl⟩)
    exact Spread.cycle_rank u
  rcases test with ⟨sz,large⟩|⟨I,c,sz,rk,sub,lo⟩
  · obtain ⟨x,p,cyc,eq₀⟩ := cy
    have eq : (↑S : Set _) = p.toSubgraph.edgeSet := by
      ext; simp [eq₀,Walk.edgeSet]
    obtain ⟨Y,g⟩ := build p.toSubgraph p.toSubgraph_connected
      (by rw [←eq,Set.ncard_coe_finset]; exact sz)
      (fun e m => (Real.rpow_le_rpow_of_exponent_le num.le
        (by linarith [ap,bp] : -Scales.lo w i j ≤ Scales.hi w i j)).trans (large e (eq.ge m)))
      eq.le (fun _ => ⟨eq.symm,large⟩)
    exact ⟨_,_,_,g⟩
  · obtain ⟨Y,g⟩ := build I c sz lo sub (fun h => by omega)
    exact ⟨_,_,_,g⟩

end
end CoulombR12.CycleStage
