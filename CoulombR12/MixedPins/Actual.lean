import CoulombR12.MixedPins.Central
import CoulombR12.MixedPins.Ratio

/-! Reconstruct the hard comparison for a true stopped history and every permitted bridge representative. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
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

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper q₀.order)
    {s₀ S : Finset (Ed q₀)} {Y₁ : Set (Ed q₀ → RoughPin)} {p₀ : Ed q₀ → RoughPin}
    {f : (Ed q₀ → RoughPin) → ℝ≥0∞} {c₁ : ℝ≥0∞}
    {wt : Ed q₀ → (Ed q₀ → RoughPin) → ℝ≥0∞}
    (home : q₀.order.z root = root) (away : Away α root)
    (vis : ∀ g ∈ Y₁, Live F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S g z₁)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {U₁ : B₁.Pulses C n}
    {g₁ g₂ : Ed q₀ → RoughPin}
open Measured (times points anchor Data)

variable (loc : Placed B₁ q₀ root)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₁) (points g₁ z₁) P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₂) (points g₂ z₂) Q hn hc')

open Moments (Lane absoluteCost)
open PinMoment (threshold)
variable (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (lane : Lane cal A w Λ d M i P)
    {j₂ : Sym2 H.verts}


variable (ok : room w cal₀ A n)
    (big : hard F.base A (edge H hn hc j₂))
    (lab : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (hi : i ≤ w.g)
open Restoration (deleted_bill)

variable {l : Primitive.Level} {J₂ : SimpleGraph H.verts}
open Primitive (high full reduced)

variable (field : B₁.B = Window.canonical F.toDensity)
    (lim : ForceTree.Limits F cal₀ w A Λ C M (pathTime w σ Z k b) (100*D) 2 n)
    (validTime : ∀ j, -a ≤ (g₁ j).1)
    {mat : Rays.Matching J₂}

include r₀ a₁ loc away delta term ok lim field validTime in
theorem comparison {η : ℝ} (cut : ForceTree.Cut l n η)
    (hv : J₂ = graph l σ A P H) :
    ForceTree.Result P hn hc (lifted (Rays.pulses B₁ C n J₂ mat) α i root t₀ U Y₀ z₁ g₁)
      Subtype.val (array α i t₀ U Y₀ g₁) η (Primitive.cap F C) := by
  subst J₂
  let J := graph l σ A P H
  let p := array α i t₀ U Y₀ g₁
  let z := base (Rays.pulses B₁ C n J mat) α i root t₀ U Y₀ z₁ g₁
  let B₂ := Short.based B₁ z
  let R := Rays.pulses B₂ C n J mat
  have v₂ : Placed B₂ q₀ root := ⟨loc.graph,loc.start⟩
  have t : ForceTree.Root P R Subtype.val p := measured_root loc a₁ (Rays.pulses B₁ C n J mat)
  obtain ⟨_,_,_,s,_⟩ := a₁.real.pay
  obtain ⟨_,u,h,m⟩ := s.actual
  have d := layout r₀ v₂ a₁ delta term ok l
  have b := measured r₀ away v₂ a₁ delta term ok l
  have n₁ := r₀.limit.n₁
  have drift := drift_budget n₁ ((Volume.top_pos w).le.trans r₀.lo) r₀.hi le_rfl
  have f := valid away v₂ a₁ validTime drift
  obtain ⟨g,vs,sc⟩ := ForceTree.measures (match₀:=mat) m (lim.facts m h.start delta term) d b f
    lim.ready lim.length
  obtain ⟨s₀,tm,reset⟩ := t.exact
  have play : Primitive.Play l P F A (B₂.change (R.forces p)) Subtype.val p C
      (ForceTree.driftFee 2 n) s₀ := ⟨field,f,ForceTree.force d mat g,tm,reset⟩
  obtain ⟨ac,fn⟩ := lim.cut cut
  have step : ForceTree.driftFee 2 n ≤ 2*Primitive.price l n :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n₁ (neg_le_neg l.max)) lim.fee
  have dn : 0 ≤ ForceTree.driftFee 2 n := mul_nonneg lim.fee (Primitive.price_nn _)
  have tr := tracks away v₂ a₁ r₀.regular.data.dp
  exact ⟨Primitive.accuracy m play (ac m h.start delta term) tr dn h.start fn le_rfl
    step (zero_le_one.trans lim.large) (cut.bound n₁),vs,sc⟩

end
end CoulombR12.MixedPins
