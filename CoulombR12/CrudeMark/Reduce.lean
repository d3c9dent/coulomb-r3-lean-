import CoulombR12.CrudeMark.High

/-! Reduction of the marked tree to small external weight at C1 or a two-visit C2 event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CrudeMark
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

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
open TreeVolume (project pack)
open Marks (wide)
open ForceGap (price)
open PairTree (amount)
open CoulombR3.Section2.Background
variable {N q q₀ B₁ ξ : ℝ}
    (z : Entry obs ε η k a₀) (atM : AtMark z j)
    (out : ¬paired a₀.q j)
    (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (bills : ForceGap.Uniform F w A τ n)
    {t₁ : Pins.Times n}
    (ht : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc z.x))
    (rel : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
      (project a₀.q t₁) (boxScaleP0 n v) y₁)

variable (fit : within F w cal A M τ n)
    (tp : 0 < τ) (cap : Capacity F w cal A M τ n (J₁ ∩ Initial.inner F S n))
    (lg : Light F w cal A τ n) (vp : 0 ≤ v)
    (margin : 100*A.ψ+6*τ+10*θ ≤ ξ+δ)

variable (sum : Major cal A τ n) (small : 4*w.p.nu < 100*A.ψ-τ)
    (freed : 7*τ+10*θ ≤ A.ψ) {K : ℝ≥0∞}

include pay info vp bills tp cap fit lg sum small freed caps ep in
theorem reduce (ηψ : η < A.ψ)
    (bk : volume (PairTree.starting F A S n) ≤ power n (-2+61*A.ψ))
    (spare : 10*θ+24*v*w.g ≤ 39*A.ψ)
    (gain : 6*τ+10*θ ≤ 4*Scales.levels w w.g)
    (rest : Missing obs d M ε θ v η C k b K) :
    OtherEdge.SelfTest obs d M ε θ v η C k b (fee w F A k η + K) := by
  intro H a₀
  obtain ⟨U,c,g⟩ := neighbor ep caps info pay bills fit tp cap lg vp a₀
    (by linarith [A.pp] : η < 100*A.ψ) bk spare gain
  obtain ⟨V,p,f⟩ := high info pay bills fit tp cap lg vp sum small freed a₀
  obtain ⟨R,r,h⟩ := rest a₀
  refine ⟨(U ∪ V) ∪ R,IntervalPool.join (IntervalPool.join c p) r,?_⟩
  intro z j a
  have q := (z.st.alarm.resolve_right (fun y => y.1 a.2.1)).2
  rcases q with (sp|ng)|u
  · change Spike z at sp
    by_cases l : large z j A.ψ
    · exact z.extend (f z j a sp l) (subset_union_right.trans subset_union_left)
    exact z.extend (h z j a (Or.inl ⟨⟨sp,l,low ep caps z a ηψ l⟩,
      separate_spike z a pay sum sp small⟩)) subset_union_right
  · exact z.extend (g z j a ng) (subset_union_left.trans subset_union_left)
  exact z.extend (h z j a (Or.inr u)) subset_union_right

end
end CoulombR12.CrudeMark
