import CoulombR12.PairStage.Height

/-! Single-edge seed with a separate zero-debt estimate for marked edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairStage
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
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)

open SimpleGraph
open Flight (adjusted)

def Alarm (F : FlowData a σ) (A : Graph.Settings) (Λ : Finset ℝ) (e : LocalEdge P) :=
  Marks.occurs F.base A.Tbar A.A A.ψ A.ε Λ e P.t₁

def Pays (F : FlowData a σ) (A : Graph.Settings) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (e : LocalEdge P) (δ : ℝ) :=
  (n:ℝ)^(-δ) ≤ adjusted F A (labels hn hc) (name e)

lemma marked (e : LocalEdge P) (z : Graph.Setup P)
    (m : Marks.marked F.base A.ψ e) : Pays F A hn hc e 0 := by
  unfold Pays adjusted
  rw [name,labels_inverse,ite_eq_left m,neg_zero,Real.rpow_zero]
  exact Flight.peak z e m

lemma pays (z : Dates.Ready cal A w.p Λ d M P) (lg : Log cal A n γ)
    (g : γ ≤ A.ψ/40) (u : Alarm F A Λ e) : Pays F A hn hc e (A.ψ/20) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rcases u with ⟨m,_⟩|⟨m,i,b⟩
  · exact (Real.rpow_le_rpow_of_exponent_le h (show -(A.ψ/20) ≤ -(0:ℝ)
      by linarith [A.pp])).trans (marked e z.setup m)
  have t := floor z lg g i b
  rw [z.size] at t
  unfold Pays adjusted
  rw [Binned.own, name,labels_inverse,ite_eq_right m]
  exact t

lemma single (e : LocalEdge P) :
    ∃ I : Full n, I.Connected ∧ Reduction.edges I = {name e} := by
  have p : (⊤ : SimpleGraph (Fin n)).Adj e.left e.right := e.property.2.2
  let I := (⊤ : SimpleGraph (Fin n)).subgraphOfAdj p
  have s : I.edgeSet = {name e} := edgeSet_subgraphOfAdj p
  refine ⟨I,Subgraph.subgraphOfAdj_connected p,?_⟩
  ext i
  change i ∈ I.edgeSet.toFinite.toFinset ↔ _
  simp [s]

lemma loss {g : Sym2 (Fin n) → ℝ} (nn : 1 < (n:ℝ))
    (s : Reduction.edges I = {name e}) (dp : 0 ≤ δ)
    (p : (n:ℝ)^(-δ) ≤ g (name e)) : Reduction.loss n g I ≤ δ := by
  simpa [Reduction.loss] using sparse_loss nn dp (Reduction.edges I) (w:=g)
    (by rw [s];simpa) ((Finset.card_filter_le ..).trans (by rw [s];simp : (Reduction.edges I).card ≤ 1))

include tr in
theorem seed (k : ℕ) (dp : 0 ≤ δ) (du : δ ≤ 6/5) (p : Pays F A hn hc e δ) :
    ∃ I : Full n, Reduction.Seed n (Graph.sums F.base A (labels hn hc) P.t₁) k I ∧
      Reduction.edges I = {name e} := by
  obtain ⟨I,c,s⟩ := single e
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  refine ⟨I,⟨c,fun i _ => tr.setup.toSetup.total_pos _ _ _ ⟨tr.pos.le,le_rfl⟩,?_,
    (loss nn s dp (le_trans p (Flight.along tr _).2)).trans du⟩,s⟩
  rw [←card_edges,s];simp

end
end CoulombR12.PairStage
