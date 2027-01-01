import CoulombR12.Returns.Selected
import CoulombR12.PairCost.Offers

/-! Prepare the two chord scales on the same launch set and observation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairCost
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

variable (req : Terms w A Λ θ v η τ d) (bd : Bounds F S w cal A M τ v (lim w.g k η) n)
    (enough : 1 ≤ b)

include par inp dp req in
lemma information (M C : ℝ) (level : μ₁ ≤ χ) (upper : 3*χ ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)}
      (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X),
      Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ (J₅ n) obs →
      Ready F w cal A Λ d M ε D Z v 2 k (b+1) n (J₅ n ∩ Initial.inner F S n) →
      Info obs cal d M ε v η χ k (b+1) (lim w.g k η) (J₅ n ∩ Initial.inner F S n) := by
  have p := scales.2.1
  have s := (SingleCycle.cost req.tree req.cycle)
  have ge : w.γ < χ := by linarith only [req.force,s.2,p,level]
  have et : η ≤ χ := s.1.trans level
  have ds : d ≤ 1/100000 := by linarith only [req.step,s.2,level,upper]
  have sv : 3*v ≤ χ := by linarith only [req.small,p,level]
  have sv₀ : 3*v ≤ 1/10000 := by linarith only [upper,level,p,sv]
  have mg : χ ≤ 1/10 := by linarith only [upper]
  obtain ⟨_,_,accuracy⟩ := Primitive.accurate Primitive.full F w A
  let N := lim w.g k η
  have std := inp.std
  filter_upwards [accuracy,
    Comparison.checks F S par.cp.cp par.dn.le par.dl (le_refl 0),
    Comparison.controls F w A std.supply,Binned.bounded F w A std.delta,
    Repeated.outbound F w A std.delta,
    SingleAnchor.limits F w cal A Λ d M ε Z dp ge std.delta
      (req.cycle.cap.trans level) req.vp.le sv,
    ChordData.scales F sv₀,ChordData.reaches F A (bulkKStar w.β),
    AnchorPath.room w cal mg,FineGate.sizes F w Z k (b+1) N upper,
    Triangle.affordable F w cal A D₁,DoubleLaunch.affordable F w cal A]
    with n ac chk ct bd out lm sc reach room sz one two X obs pn rd
  have term : Graph.Terminal w D Z n := pn.opt.prep.term
  refine ⟨std.len,et,ds,fun x i => ⟨pn.survey.init x i,pn.survey.core x i⟩,?_,
    chk,par.rep,rd,lm term,sc,reach,room,std.supply,sz,one,two⟩
  intro x
  have s := (obs.good x).start
  have h := obs.first x
  refine ⟨s,?_,(ac h s std.delta term).1,ct h s std.delta term,bd h s term,out h s term⟩
  rw [obs.initial]
  exact pn.survey.core x

end
end CoulombR12.PairCost
