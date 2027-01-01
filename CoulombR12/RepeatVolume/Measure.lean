import CoulombR12.RepeatVolume.Family

/-! Reflection invariance and domination of the full signed law on the selected edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open Interior
open Measured (Data Ready anchor times points)
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}
open scoped CoulombR12.Volume
open Volume (laws)
open FirstEquality (power power_plus power_le)
open Seeds (Inner read)
open VelocityPath (Smooth Last factor)
variable {p : PhasePoint} {g g' : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    {J₀ : ℕ} {R Y : ℝ≥0∞} {ρ θ h : ℝ}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (off : marks a₀ = ∅)
open RepeatPins (Trace Place endPin)
open VelocityVolume (area plain)
open RepeatMeasure (price)
open Returns (Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {u : H.verts} {j₀ : Ed a₀.q}
    {chk : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (site : Place a₀ x y u z j₀ j l)
    (cp : 0 ≤ C) (sc : RepeatHit.Size F w l n)

lemma preserves (a₀ : Specification.Route w H) (j : Ed a₀.q) (y : H.verts)
    (cal : Calibration F.base) (A : Graph.Settings) (v : ℝ) (L : Volume.Shell a₀.q) :
    let μ := Volume.laws w cal A v L a₀.F j
    MeasurePreserving (endPin a₀ j y) μ μ := by
  intro μ
  by_cases h : (a₀.turn.child j).val = y.val
  · rw [show endPin a₀ j y = id from funext (fun p => ite_eq_left h)]
    exact MeasurePreserving.id _
  rw [show endPin a₀ j y = Interior.flipPin from funext (fun p => ite_eq_right h)]
  exact Interior.flip_law ..

variable (len : a = A.Tbar)
include r₀ off site cp sc len in
lemma measure (S₁ : Set RoughPin) (np : ¬paired a₀.q j)
    (live : ∀ q ∈ S₁, ∃ P, Trace F w A S C chk m₁ a₀ x y u z j₀ j p (update g j q) P) :
    laws w cal A v L a₀.F j S₁ ≤ price F w A C n := by
  rcases S₁.eq_empty_or_nonempty with rfl|⟨q,h⟩
  · rw [measure_empty];exact bot_le
  obtain ⟨P,v₀⟩ := live q h
  have nonempty : (family F w A S C chk m₁ a₀ x y u z j₀ j p g).Nonempty := ⟨P,q,v₀⟩
  obtain ⟨X₁,X₂,c,e,r,b⟩ := cover site cp sc nonempty
  let Z₀ := RepeatMeasure.tagged chk m₁ X₁ X₂ (CommonPath.limit F w C)
  have s : S₁ ⊆ endPin a₀ j y ⁻¹' Z₀ := by
    intro q h
    obtain ⟨B,u⟩ := live q h
    exact b q B u
  refine (measure_mono s).trans (((preserves a₀ j y cal A v L).measure_preimage_le Z₀).trans ?_)
  rw [Volume.price_eq _ _ _ _ _ _ _ np,ite_eq_right (plain off site.last.1),one_smul]
  obtain ⟨m,h₁,d⟩ := (r₀.fees.control a₀.q ((Volume.top_pos w).le.trans r₀.lo) r₀.hi j).dom
  refine (d Z₀).trans ?_
  rw [smul_apply,smul_eq_mul,RepeatMeasure.price]
  apply mul_le_mul_right
  have dn : 0 ≤ CommonPath.limit F w C := by
    unfold CommonPath.limit;linarith [F.pos,(TreeVolume.boundsR F.base w.β).1]
  rw [←len]
  exact RepeatMeasure.cost m₁ sc ((Primitive.center F).1.trans F.origin.2)
    (Volume.extent_pos w F.base) c e r dn m

end
end CoulombR12.RepeatVolume
