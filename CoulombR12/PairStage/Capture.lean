import CoulombR12.PairStage.Column

/-! Omit the unique tagged normalization and keep the physical factors on other edges. -/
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
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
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
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)
open ChordSection (Info zone)
open Admission (witnesses extract Eligible)
open Selection (decode)
open TreeVolume (project pack)
variable {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁} {h : Anchor.Mount a₀}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (price : FullMark.Prices F w cal A M 2 v τ n (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (vp : 0 ≤ v)
    (margin : MarkCost.Margin w A v θ τ δ μ₁)
    (z : Lone obs ε η δ μ₁ k a₀ x₁ h.slot.val)
    (cyc : graphNullity (graphOf a₀).coe ≠ 0)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

variable {G₀ : Volume.Shell a₀.q → Set (Inner (internal a₀))}
    (mg : ∀ L, MeasurableSet (G₀ L))
    (sub : ∀ L, extract a₀ '' witnesses obs a₀ v T₁ L ⊆ G₀ L)
    (incl : zone obs d M ε η μ₁ k (b+1) h ⊆ T₁)

def upper (F : FlowData a σ) (A : Graph.Settings) (δ : ℝ) (a₀ : Specification.Route w H)
    (j : Ed a₀.q) (G : Volume.Shell a₀.q → Set (Inner (internal a₀))) (L : Volume.Shell a₀.q) :=
  Interior.weight (internal a₀) (G L) (FullMark.inverse F.base A n (L.speed j) * power n δ)

include mg in
lemma measurable_upper (F : FlowData a σ) (A : Graph.Settings) (δ : ℝ)
    (j : Ed a₀.q) (L : Volume.Shell a₀.q) :
    Measurable (upper F A δ a₀ j G₀ L) :=
  Interior.measurable_weight (mg L)

include z acc sub in
lemma pays_mark {t : Pins.Times n} (e : (x₁,t) ∈ T₁)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc x₁))
    (y : Phases (Ed a₀.q) × PhasePoint) (rel : Seeds.reads (Specification.Seat.zero a₀)
      (obs.paths x₁) (project a₀.q t) (boxScaleP0 n v) y) :
    Restriction.corrected F.base A a₀.q a₀.F (internal a₀) obs.hn (obs.hc x₁) * 1 ≤
    upper F A δ a₀ h.slot.val G₀ L
      (Seeds.extend (internal a₀) (read (internal a₀) (pack (project a₀.q t) y))) := by
  let q := pack (project a₀.q t) y
  have tr := obs.first x₁
  have hit : ((x₁.val,t),q) ∈ witnesses obs a₀ v T₁ L :=
    ⟨⟨(x₁,t),⟨e,sh⟩,rfl⟩,(Restriction.identify
      (acc x₁ t e).real (obs.initial x₁)).mpr rel⟩
  have ok : read (internal a₀) q ∈ G₀ L := sub L ⟨_,hit,rfl⟩
  rw [upper,Interior.weight,Seeds.read_extend,indicator_of_mem ok]
  apply MarkCost.omit_one (B:=F.base) (L₁:=L) (A:=A) z.has tr.setup.size sh
  rw [mul_one]
  exact MarkCost.rest_le tr z.co z.total _

include pay z acc mg sub incl in
lemma capture :
    (Admission.trial obs a₀ false u (U:=upper F A δ a₀ h.slot.val G₀)
      (measurable_upper mg F A δ h.slot.val)).Captures obs d M v k b x₁ 1 := by
  have reg := (pay.survey.post x₁).1
  have take (t : Pins.Times n)
      (e : t ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc x₁) H a₀.free) :
      (x₁,t) ∈ T₁ := incl ⟨z.sparse,z.ok,Admission.shift e⟩
  refine ⟨a₀.free,rfl,Admission.request a₀ z.ok.2.2.1,?_⟩
  exact Seeds.ordinary (b:=b+1) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β)
    reg.toSchedule (fun t e => ⟨(x₁,t),take t e,rfl⟩)
    (fun t e => (acc _ _ (take t e)).real)
    (fun t e _ sh y rel => pays_mark z acc sub (take t e) sh y rel)

end
end CoulombR12.PairStage
