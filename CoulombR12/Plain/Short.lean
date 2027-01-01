import CoulombR12.Plain.Path
import CoulombR12.Plain.Real

/-! Avoiding the marked children recovers the physical scale, lower window and last time. -/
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

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

open Unmarked (back)
open Measured (times)
open TreeVolume (project)

lemma window {i j : Fin n} (ne : i ≠ j) (len : a = A.Tbar)
    {t₀ : ℝ} (time : t₀ ∈ Dates.domain A (labels hn hc s(i,j))) :
    -P.pulseInitialWindow i j a ≤ t₀ := by
  rw [len]
  have h := time.1
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using ne)) with f|f
  · rwa [f.1,f.2] at h
  rw [f.1,f.2,GroupSystem.pulseInitialWindow,P.r_symm j i,P.qScale_symm j i] at h
  exact h

lemma point {i j : Fin n} {t₀ : ℝ}
    (s : Dates.Ready cal₀ A w.p Λ d M P) (len : a = A.Tbar)
    (ne : i ≠ j) (lo : (n:ℝ)^(-Monitor.α₀) ≤ ForceTree.weight F A hn hc i j)
    (r : Dates.Reading F.base A w (labels hn hc s(i,j)) J d M t₀) :
    ForceTree.Point F A hn hc i j t₀ d := by
  refine ⟨ne,lo,?_,window ne len r.time,r.time.2⟩
  have x := r.point
  rw [s.size] at x
  exact x

variable (a₁ : Compatible w F.base A k hn hc a₀)
    (l : Room w A) (p : Dense w F.base A H hn hc)
    (loc : Placed B₁ a₀.q a₀.x) (bound : Ordering.Bounds w cal₀ A k K d n)
    (v₁ : Moments.Lane cal₀ A w Λ d M a₀.i P)
    (len : a = A.Tbar) (dp : d+Monitor.α₀/2 ≤ 1/10)
    (dates : t ∈ Dates.admitted F.base A w (labels hn hc) H k b d M Z J hn)

include a₁ l p loc bound v₁ len dp dates in
theorem short (u : H.verts → RoughPin) (eq : times (back a₀.turn u) = project a₀.q t)
    (m : s(x,y) ∈ Retiming.remaining B₁ (Anchors.marked a₀.turn a₀.F) (chords a₀.q)) :
    ShortPath F A hn hc B₁ Subtype.val u x y d := by
  have h := (Finset.mem_filter.mp m).1
  refine ⟨chord a₁ l p loc bound v₁ h,dp,?_⟩
  intro i j e g
  obtain ⟨z,rfl,rfl⟩ := loc.all a₀.away e
  have off : ¬Volume.tagged a₀.F a₀.q z := fun w =>
    Retiming.clean m _ g (Finset.mem_image.mpr ⟨z,(Anchors.mark z).mpr w,rfl⟩)
  have clear := mt (a₁.dist _ (mem_label a₀.span z)).mp off
  have read := Dates.reading v₁.data dates (mem_label a₀.span z) (fun y => clear y.1)
  have time : (u (a₀.turn.child z)).1 = t (label a₀.q z) := congrFun eq z
  rw [time]
  apply point v₁.data len (a₀.turn.ne z)
    ((path a₁ v₁.data l p loc h z g).resolve_left off) (J:=J)
  unfold label at read ⊢
  rw [a₀.turn.names] at read ⊢
  exact read

end
end CoulombR12.Plain
