import CoulombR12.Returns.Selected
import CoulombR12.CycleFast.Hidden
import CoulombR12.PairCost.Theorem
import CoulombR12.CycleCoarse.Offers

/-! Combine all rooted comparisons for sparse graphs with the coarse tree and ordinary tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCost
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
open PairStage (debt)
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
open CycleStage (Entry)
open CycleBins (Funds)
open CycleLarge (Policy)
open CycleInvoice (Price)
open CycleCoarse (Cold)
open Interior (overhead)
variable {R Q₁ ξ : ℝ} {D₀ : Set PhasePoint}
    (req : PairCost.Terms w A Λ θ v η τ d)
    (bd : PairCost.Bounds F S w cal A M τ v (lim w.g k η) n)
    (full : lim w.g k η ≤ b)
    (pol : Policy w θ v η τ)
    (pr : Price F w A k η τ n)
    (sm : CyclePeak.Small cal A d τ n)
    (lg : CycleShield.LogBound F w A n)
    (pc : JumpTest.cap cal w ≤ (n:ℝ)^τ)
    (g : Funds F S w A τ R Q₁ ξ v η k n D₀)
    (z : Entry obs cal ε η k a₀)

def cost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η τ : ℝ) :=
  CyclePair.room F w A k η + 1 + (CycleExtra.cost w k η σ +
    (CycleExtra.cost w k η σ + (CycleFast.cost w k η τ σ + (1+1))))

lemma finite : cost F w A k η τ ≠ ⊤ := by
  unfold cost
  have a := CyclePair.finite F w A k η
  have b := CycleExtra.finite (w:=w) (k:=k) (η:=η) (σ:=σ)
  have c := CycleFast.finite (w:=w) (k:=k) (η:=η) (τ:=τ) (σ:=σ)
  finiteness

include req in
lemma space : overhead A v ≤ 100*μ₁ ∧ overhead A v ≤ Initial.ud/2 := by
  have u : 100*μ₁ ≤ Initial.ud/2 := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η,Initial.ud]
  have s : overhead A v ≤ 100*μ₁ := by
    unfold Interior.overhead
    linarith only [req.cycle.cap,req.small,CycleSparse.scales.1]
  exact ⟨s,s.trans u⟩

include pay info info₀ req bd full pol pr sm lg pc g z in
theorem cold : Cold obs cal d M ε θ v η k b a₀ (cost F w A k η τ) := by
  obtain ⟨p,q⟩ := space req
  obtain ⟨_,cut⟩ := bd.cut
  have h := req.tree.caps
  have e := pol.ep
  have accept := CycleFunds.accept (θ:=θ) pay info h full e z g
  have l := CycleExtra.covered (θ:=θ) pay info h full e z info₀ g q
  have r := CycleExtra.covered (θ:=θ) pay info h full e z info g q
  have u := CycleFast.hidden pay info h full e z pol pr g bd.core bd.small bd.middle cut.first p lg pc
  have t := CycleGather.close pay info h full e z pol pr g
  refine (accept.union (l.union (r.union (u.union t)))).imp ?_ le_rfl
  intro x c
  rcases CyclePeak.split pay info h x pol pr sm bd.core.bills bd.small with a|a|a
  · exact .inl a
  · exact (c a).elim
  exact .inr (CycleChoice.split pay info h x pol pr a c)

end
end CoulombR12.CycleCost
