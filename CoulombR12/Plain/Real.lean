import CoulombR12.Plain.Ticket

/-! Plain selection has empty prescriptions and every paired edge carries a mark. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Plain
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}


open TreeVolume (project)
open Volume (Realizes paired tagged)

lemma valid (a₀ : Ticket w g H)
    (gap : Extraction.Gap B A w (labels hn hc) H a₀.i) :
    Dates.Valid B A w (labels hn hc) H b a₀.request := by
  refine ⟨a₀.slot,gap,by simp [Ticket.request],fun _ _ m => ?_⟩
  simp [Ticket.request] at m

lemma realization (a₁ : Compatible w F.base A k hn hc a₀)
    (s : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (req : Dates.Valid F.base A w (labels hn hc) H b a₀.request)
    (h : t ∈ Dates.admitted F.base A w (labels hn hc) H k b d M Z a₀.request hn) :
    Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q .plain false
      (project a₀.q t) 0 a₀.F a₀.S P := by
  refine ⟨hn,hc,t,s,a₁.res,trivial,rfl,a₁.res.gen,a₁.dist,a₁.main,
    Response.readings rfl rfl req ?_ h,fun _ _ => ⟨le_rfl,s.data.date.le⟩,?_⟩
  · intro e _ m; simp [Ticket.request] at m
  intro e m; rw [a₀.middle] at m; contradiction

lemma block_tagged (a₁ : Compatible w B A k hn hc a₀)
    (j : Ed a₀.q) (m : paired a₀.q j) : tagged a₀.F a₀.q j := by
  have v : j.val ∈ a₀.q.order.R.edgeSet := m
  rw [a₁.res.gen.pairs] at v
  exact (a₁.dist _ (mem_label a₀.span j)).mp (Pruning.mem_pairs.mp v).2.1

end
end CoulombR12.Plain
