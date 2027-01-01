import CoulombR12.MeasuredChord.Theorem

/-! The same retained history localizes the old local root and supplies the chord witness. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MeasuredChord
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
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)
open Specification (twig)
open ChordFlight (spoke spoke_adj)
open SelectedPins (pin cost)

open OneChord (join spine others onTree Path)
open AnchorVolume (admits restricted Sections)
open TreeVolume (Config)
open AnchorFlight (Board Setup Peak date motion fee estimate measured board paper_sizes)
open Restoration (R Rp)
open CoulombR12.Tree (μ₀ μ₁)
variable {N Q₀ M₁ Y K : ℝ} {J : ℝ≥0∞}
    {E : Set (Config (spine a₀) × PhasePoint)} {q : RoughPin}
    {u v₀ : spine a₀ → RoughPin} {z' z'' : PhasePoint}
    {U : RoughSpatialField} {m₁ : ℕ}
    {clock : (spine a₀ → RoughPin) → ℝ}
    (mp : 0 ≤ M₁) (wide : 2*w.p.lam ≤ μ₀)
    (bd : Board w (B:=F.extended) cal A.A Z M₁ μ₁ (A.ψ/1000) μ₀ n m₁)
    (card : Fintype.card a₀.J.verts ≤ m₁)
    (fld : TreeVolume.Kick.FieldOnInterval F.extended U)

variable {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {x₁ x₂ : X} {p p' : PhasePoint} {f f' : Ed a₀.q → RoughPin}
    (info : ChordSection.Info obs cal d M ε v η μ₁ k b J₀ J₁)
    (two : 2*(fee (B:=F.extended) cal M₁ m₁*R (2*μ₁) n) ≤ boxScaleP0 n μ₁)
open ChordFlight (spoke_name restore_name)
open RepeatPins (orient_time)

def Located (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η : ℝ) (k b : ℕ) (J₁ : Set PhasePoint)
    (h : Anchor.Mount a₀) (x y : a₀.J.verts) (L : Volume.Shell a₀.q)
    (M₁ Q₀ : ℝ) (clock : (spine a₀ → RoughPin) → ℝ) (t : Config (spine a₀)) (z : PhasePoint) :=
  ∃ (a : X) (f : Ed a₀.q → RoughPin) (origin : PhasePoint),
    Path obs cal d M ε v η μ₁ k b J₁ h x y L a f origin ∧
    (∀ i : spine a₀, t.1 i = f i.val) ∧
    Center F w cal A Z M₁ Q₀ h (obs.paths a) t.1 z ∧
    clock t.1 ∈ Icc (-F.extended.Tbar) (obs.paths a).t₁ ∧
    ‖t.2 - TreeVolume.actual (obs.paths a) (code a₀ h.layout.root) (clock t.1)‖ ≤ R (2*μ₁) n

lemma Located.source {u : Config (spine a₀)}
    (t : Located obs cal d M ε v η k b J₁ h x₀ y₀ L M₁ Q₀ clock u z₁) :
    Source obs cal d M ε v η k b J₁ h x₀ y₀ L M₁ Q₀ u z₁ := by
  obtain ⟨a,f,p,r,e,c,_⟩ := t
  exact ⟨a,f,p,r,e,c⟩

lemma Located.witness {u : Config (spine a₀)}
    (t : Located obs cal d M ε v η k b J₁ h x₀ y₀ L M₁ Q₀ clock u z₁) :
    AnchorVolume.Witness (B:=F.extended) w cal A Z M₁ Q₀ n h.toFrame clock u z₁ := by
  obtain ⟨a,_,_,_,_,⟨e,Λ,d,m,r,b,s,l,t',j,k⟩,u',w⟩ := t
  exact ⟨obs.paths a,e,code a₀,Λ,d,m,r,b,s,l,t',j,k,u',w⟩

include info in
lemma finite (plain : ∀ i ∈ internal a₀, ¬tagged a₀.F a₀.q i ∧ ¬paired a₀.q i)
    (L : Volume.Shell a₀.q) (i : spine a₀) :
    IsFiniteMeasure (onTree a₀ (laws w cal A v L a₀.F) i) := by
  obtain ⟨t,p⟩ := plain _ (mem i)
  unfold OneChord.onTree
  rw [Volume.price_eq _ _ _ _ _ _ _ p,ite_eq_right t,one_smul]
  have o := info.ready
  exact ⟨(o.fees.control a₀.q ((Volume.top_pos w).le.trans o.lo) o.hi i.val).mass.trans_lt
    ENNReal.ofReal_lt_top⟩

end
end CoulombR12.MeasuredChord
