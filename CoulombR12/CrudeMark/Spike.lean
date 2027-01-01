import CoulombR12.CrudeMark.Issue

/-! The self threshold forces a separate pin and a quantitatively large primary height. -/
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

def Spike (z : Entry obs ε η k a₀) :=
  (obs.paths z.x).N^(100*A.ψ) ≤ z.e.initialScale *
    Marks.wt z.e σ A.Tbar A.A (obs.paths z.x).t₁

def Major (cal : Calibration F.base) (A : Graph.Settings) (τ N : ℝ) :=
  Dates.cost cal A * Real.log N ≤ N^τ

theorem major (cal : Calibration F.base) (A : Graph.Settings) (tp : 0 < τ) :
    ∀ᶠ N : ℝ in atTop, Major cal A τ N := by
  have c : 0 < Dates.cost cal A := by
    unfold Dates.cost Calibration.qf
    positivity [F.base.hT,cal.pos2,cal.pos3,cal.hp,zero_lt_one.trans_le cal.cq,cal.cp,A.ap]
  exact (eventually_log_lt_power tp c).mono fun _ h => h.le

lemma upper_mass (reg : Dates.Ready cal A w.p Λ d M P) (h : Major cal A τ n)
    (iso : Isolated F.base e A.ε) :
    e.initialScale * Marks.weight e σ A.Tbar A.A ≤ P.N^τ * primary e := by
  have u := reg.cert e iso
  obtain ⟨G,x,_⟩ := u
  have eq : G.Dscale = primary e := by rw [G.peak_eq,x];rfl
  have p := Dates.mass_upper A reg.setup.n₃ (reg.cert _ iso)
  have y : Dates.cost cal A * Real.log P.N ≤ P.N^τ := by rw [reg.size];exact h
  change _ * Dates.mass F.base A e ≤ _
  rw [←x] at p ⊢
  rw [←eq,G.Dscale_eq,mul_left_comm ((P.N)^τ)]
  exact mul_le_mul_of_nonneg_left (p.trans (mul_le_mul_of_nonneg_right y G.Wscale_pos.le)) G.hQ.le

variable (sum : Major cal A τ n) (sp : Spike z)

include sum pay atM sp in
lemma spike :
    (obs.paths z.x).N^(100*A.ψ-τ) ≤ primary z.e := by
  have reg := (pay.survey.post z.x).1
  have q := upper_mass reg sum (reg.marks _ atM.2.1)
  unfold Spike at sp
  rw [(Marks.wt_cont reg.setup.h0 (show 0 < σ from F.base.hT)
    A.tp A.ap reg.setup.n₃ z.e).2] at sp
  rw [Real.rpow_sub (obs.paths z.x).hN,div_le_iff₀' (by positivity [(obs.paths z.x).hN])]
  exact sp.trans q

include atM in
lemma paired_eq : paired a₀.q j ↔ Extraction.block F.base A w a₀.i z.e := by
  rw [paired,z.co.res.gen.pairs,Ordering.blk,Pruning.mem_pairs]
  have x := PairTree.named z atM
  change _ ∧ Extraction.block F.base A w a₀.i (labels obs.hn (obs.hc z.x) (label a₀.q j)) ↔ _
  rw [x,name,labels_inverse]
  exact and_iff_right (SimpleGraph.edgeSet_mono a₀.span j.property)

include sum pay atM sp in
lemma separate_spike (t : 4*w.p.nu < 100*A.ψ-τ) : ¬paired a₀.q j := by
  intro p
  have h := (spike z atM pay sum sp).trans ((paired_eq z atM).mp p).2
  have l : Scales.levels w (a₀.i+1) ≤ w.p.nu := by
    rw [← Scales.start];exact (Scales.mono w).antitone (Nat.zero_le _)
  exact (Real.rpow_lt_rpow_of_exponent_lt
    (by linarith [(obs.first z.x).setup.n₃] : 1 < (obs.paths z.x).N)
    (by linarith : 4*Scales.levels w (a₀.i+1) < 100*A.ψ-τ)).not_ge h

include sum pay atM sp sh out in
lemma spike_height : (n:ℝ)^(100*A.ψ-τ) ≤ 2*L.height j := by
  have r := ((sh j (PairTree.tag z atM)).2 out).2
  rw [IntervalCapture.see (PairTree.named z atM)] at r
  have l := spike z atM pay sum sp
  rw [(obs.first z.x).setup.size] at l
  exact l.trans r

end
end CoulombR12.CrudeMark
