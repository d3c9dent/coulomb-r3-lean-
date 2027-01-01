import CoulombR12.MixedPins.AtZero

/-! True retained translations have zero error, with bridge representatives paid from the original box scale. -/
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

include a₁ in
lemma latest (j : Ed q₀) : (g₁ j).1 ≤ P.t₁ := by
  obtain ⟨_,_,_,h,p⟩ := a₁.real.pay
  have t := p.times h.data _ (a₁.real.member j)
  rw [put_eq] at t
  exact t

include a₁ in
lemma read_value (j : Ed q₀) :
    ‖(value α i t₀ U Y₀ g₁ j).2 - Restoration.segment P (α.child j) (α.father j)
      (value α i t₀ U Y₀ g₁ j).1‖ ≤ 2*boxScaleP0 n v := by
  have p := boxScaleP0_pos (d:=v) (show 0 < (n:ℝ) by linarith [a₁.real.size])
  unfold value
  split
  next z =>
    have t := (a₁.anchor_in j).1
    have s : (g₁ j).2 = point (H:=H) P (α.child j) (α.father j) (anchor α i (times g₁) t₀ U Y₀ j) :=
      a₁.measured z
    simp only [s,Restoration.segment,cast_zero _ t,pin,max_eq_left t,point,sub_self,norm_zero]
    positivity
  next z =>
    by_cases a : lost q₀ j
    · exact cell_near p (a₁.rel.free j a)
    have r := a₁.rel.kept j (not_not.mp a)
    rw [datum,ite_eq_right (fun h => z h.1)] at r
    change ‖(points g₁ z₁).1 j - truth α (times g₁) P j‖ ≤ _
    rw [r,sub_self,norm_zero]
    positivity

include a₁ loc away in
lemma valid (h : ∀ j, -a ≤ (g₁ j).1) {R : ℝ} (c : 2*boxScaleP0 n v ≤ R) :
    Primitive.Valid B₁ P Subtype.val (array α i t₀ U Y₀ g₁) R := by
  intro x y e
  obtain ⟨j,rfl,rfl⟩ := loc.all away e
  rw [entry (loc.inj away)]
  refine ⟨?_,(read_value a₁ j).trans c⟩
  unfold value
  split
  · exact Icc_subset_Icc B₁.reg.origin.1 le_rfl (a₁.anchor_in j)
  exact ⟨h j,latest a₁ j⟩

lemma drift_budget (n₁ : 1 ≤ (n:ℝ)) (lo : 0 ≤ v) (hi : v ≤ 1/18) {P₀ : ℝ} (p : 2 ≤ P₀) :
    2*boxScaleP0 n v ≤ ForceTree.driftFee P₀ n :=
  mul_le_mul p ((Volume.radius_small n₁ lo hi).2.trans (Real.rpow_le_rpow_of_exponent_le n₁
    (by norm_num [Primitive.full] : -(1/3:ℝ) ≤ -Primitive.full.loss)))
    (boxScaleP0_pos (by linarith)).le (by linarith)

end
end CoulombR12.MixedPins
