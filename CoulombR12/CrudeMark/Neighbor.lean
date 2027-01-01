import CoulombR12.CrudeMark.Spike

/-! Both rooted blocks and separate marks with a neighbour at the C1 threshold. -/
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

include pay info vp bills tp cap fit lg in
theorem offer (a₀ : Specification.Route w H) (m : 100*A.ψ+6*τ+10*θ ≤ ξ+δ) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (limit w F.base A k η) U ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j → ¬paired a₀.q j →
        MarkCost.rest F.base A a₀ j obs.hn (obs.hc z.x) ≤ power n (-δ) →
        (ξ ≤ 4*Scales.levels w w.g ∨ (n:ℝ)^ξ ≤ primary z.e) →
          z.done d M v b U := by
  by_cases a : ∃ (z : Entry obs ε η k a₀) (j : Ed a₀.q), AtMark z j ∧ ¬paired a₀.q j
  · obtain ⟨z,j,h,o⟩ := a
    obtain ⟨U,c,f⟩ := issue z h o info pay bills fit tp cap lg vp m
    refine ⟨U,c,?_⟩
    intro y j₀ t _ r q
    have l := OtherEdge.single_label t.2.2 h.2.2.has
    rw [l] at t r
    refine f y t r ?_
    intro L sh t' ht g rel
    have u := ((sh j (PairTree.tag y t)).2 o).2
    rw [IntervalCapture.see (PairTree.named y t)] at u
    rcases q with x|x
    · exact (Real.rpow_le_rpow_of_exponent_le info.sizes.nn x).trans
        (separate_height y t o info pay ht sh rel)
    exact x.trans u
  obtain ⟨u,h⟩ := IntervalPool.idle pay a₀ θ
  exact ⟨{u},h.more bot_le,fun z j m p _ _ => (a ⟨z,j,m,p⟩).elim⟩

def Next (z : Entry obs ε η k a₀) :=
  Marks.neighbor z.e σ A.Tbar A.A ((obs.paths z.x).N^(100*A.ψ)) (obs.paths z.x).t₁

def large (z : Entry obs ε η k a₀) (j : Ed a₀.q) (δ : ℝ) :=
  MarkCost.rest F.base A a₀ j obs.hn (obs.hc z.x) ≤ power n (-δ)

def total (w : Coordinates.Range) (F : FlowData a σ) (A : Graph.Settings) (k : ℕ) (η : ℝ) :=
  limit w F.base A k η * ENNReal.ofReal 2 + limit w F.base A k η

include pay info vp bills tp cap fit lg caps ep in
theorem neighbor (a₀ : Specification.Route w H) (ηψ : η < 100*A.ψ)
    (bk : volume (PairTree.starting F A S n) ≤ power n (-2+61*A.ψ))
    (spare : 10*θ+24*v*w.g ≤ 39*A.ψ)
    (gain : 6*τ+10*θ ≤ 4*Scales.levels w w.g) :
    ∃ U : Set (Test a₀), Issued obs M ε Z v C θ η k b (total w F A k η) U ∧
      ∀ z : Entry obs ε η k a₀, ∀ j, AtMark z j → Next z → z.done d M v b U := by
  obtain ⟨U,c,f⟩ := PairTree.neighbor_block ep caps vp info pay bk spare ηψ a₀
  obtain ⟨V,g,r⟩ := offer info pay bills fit tp cap lg vp a₀
    (show 100*A.ψ+6*τ+10*θ ≤ 4*Scales.levels w w.g+100*A.ψ by linarith)
  refine ⟨U ∪ V,IntervalPool.join c g,?_⟩
  intro y j m p
  by_cases a : paired a₀.q j
  · exact y.extend (f y j m a p) subset_union_left
  exact y.extend (r y j m a
    (PairTree.neighbor_rebate ep caps y m.1 (PairTree.named y m) ηψ p)
    (Or.inl le_rfl)) subset_union_right

end
end CoulombR12.CrudeMark
