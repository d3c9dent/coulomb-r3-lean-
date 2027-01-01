import CoulombR12.RepeatPins.Certify

/-! One pair of comparison paths covers the entire section of the last rough pin. -/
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

def family (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (S : Threshold W₀ (Initial.law F.extended)) (C : ℝ)
    (chk : Comparison.Check F S c₀ d₁ D₁ 0 n) (m₁ : ℕ)
    (a₀ : Specification.Route w H) (x y u z : H.verts)
    (j₀ j : Ed a₀.q) (p : PhasePoint) (g : Ed a₀.q → RoughPin) :=
  {P : GroupSystem n | ∃ q : RoughPin, Trace F w A S C chk m₁ a₀ x y u z j₀ j p (update g j q) P}


include site in
lemma shared (v : H.verts) (m : v ∈ a₀.J.verts) :
    CommonPath.Shared F w A C (family F w A S C chk m₁ a₀ x y u z j₀ j p g) v.val := by
  refine ⟨RepeatPins.pulse a₀ j₀ σ x u v (g j₀),?_⟩
  rintro B ⟨q,t⟩
  have f := t.fits _ m
  rwa [update_of_ne site.ne] at f

lemma relative (i v : H.verts) (hi : i ∈ a₀.J.verts) (hv : v ∈ a₀.J.verts)
    (e : a₀.q.tree.Adj i v) (ne : s(i,v) ≠ j.val) :
    CommonPath.Relative (family F w A S C chk m₁ a₀ x y u z j₀ j p g) i v := by
  let k : Ed a₀.q := ⟨s(i,v),e⟩
  have m := (Chords.inside_mem k).mpr (a₀.held.internal hi hv e)
  refine ⟨pin (g k).1,RepeatPins.difference a₀ k v (g k),?_⟩
  rintro B ⟨q,t⟩
  have h := t.relative k m
  rw [update_of_ne (show k ≠ j from fun eq => ne (congrArg Subtype.val eq))] at h
  exact ⟨h.1,h.2 _ _ (show label a₀.q k = s(v.val,i.val) from Sym2.eq_swap)⟩

include site cp sc in
theorem cover (a : (family F w A S C chk m₁ a₀ x y u z j₀ j p g).Nonempty) :
    ∃ X₁ X₂ : ℝ → PhasePoint, Continuous X₁ ∧ Continuous X₂ ∧
      Branch.Speed (fun t => (X₂ t).1) σ (CommonPath.limit F w C) ∧
      ∀ q P, Trace F w A S C chk m₁ a₀ x y u z j₀ j p (update g j q) P →
        endPin a₀ j y q ∈ RepeatMeasure.tagged chk m₁ X₁ X₂ (CommonPath.limit F w C) := by
  have big : ‖p‖ ≤ TreeVolume.spanR F.base w.β+1 := by
    obtain ⟨_,_,t⟩ := a
    exact t.root
  obtain ⟨X₂,t₂,d⟩ := CommonPath.target a (shared site x site.left)
    (by rintro _ ⟨_,t⟩;exact t.init) cp big
  obtain ⟨X₁,t₁⟩ := CommonPath.launch a (shared site) (relative (j:=j)) site.last t₂
  refine ⟨X₁,X₂,t₁.1,t₂.1,d,?_⟩
  intro q P t
  have v := RepeatMeasure.capture cp sc t₁ t₂ (show P ∈ family F w A S C chk m₁ a₀ x y u z j₀ j p g
    from ⟨q,t⟩) t.tested t.permit t.late
  rwa [update_self] at v

end
end CoulombR12.RepeatVolume
