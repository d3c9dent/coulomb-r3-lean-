import CoulombR12.MixedPins.Fee

/-! Joint costs of projected marks and changed weak edges on an outward tree. -/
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

variable (reg : ExteriorBounds.Regime w cal₀ A)
    (lay : ForceTree.Layout Primitive.full P A B₁ U₁.H Subtype.val)
    (ch : ∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁)

variable (each : ∀ g ∈ Y₁, ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g) (points g z₁) P hn hc ∧
    (∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁) ∧
    ForceTree.Layout Primitive.full P A B₁ U₁.H Subtype.val)

variable (len : a = A.Tbar)

include pr home away loc reg each len in
theorem weak_section (sub : s₀ ⊆ S) (cur : j₁ ∈ s₀)
    (order : ∀ j ∈ s₀, rank α root U j₁ ≤ rank α root U j)
    (t : ¬tagged U q₀ j₁) (p₀ : Ed q₀ → RoughPin) :
    localGap Y₁ (tagged U q₀) s₀ j₁ p₀ (fee U₁ α i root t₀ U Y₀ z₁ A.ζ j₁)
      A.Tbar F.base.T (Inflate.stretch B₁.B a σ) n A.ζ 1 := by
  rintro ⟨g,h,u⟩
  obtain ⟨Q,hn,hc',a₂,c,l⟩ := each g h
  let U₂ := lifted U₁ α i root t₀ U Y₀ z₁ g
  let f := Inflate.gap U₂ (fun _ => α.father j₁) (α.child j₁)
  let p := array α i t₀ U Y₀ g
  refine ⟨fun x => f (update p (α.child j₁) x),
    (Inflate.gap_meas ..).comp (measurable_update p),?_,?_⟩
  · rw [←len]
    exact Inflate.fixed_gap (U:=U₂) (pred:=fun _ => α.father j₁)
      (loc.branch away j₁) (unlocked away loc a₂ reg l c _ (sub cur)) p
  rintro q ⟨d,v⟩
  obtain ⟨P,_,hc,a₁,ch,lay⟩ := each q d
  exact (fee_eq pr home away loc a₁ a₂ reg lay ch sub t order v u).le

include r₀ pr home away loc reg each len scope in
theorem tree_section {L₀ : ℝ}
    (pay : Inflate.cost n (Volume.constant w F.base A) F.base.T A.Tbar A.ζ
      (Inflate.stretch B₁.B a σ) 1 ≤ 1/(L₀*blockCount n))
    (mf : Measurable f)
    (active : ∀ q, equal S p₀ q → f q ≠ 0 → q ∈ Y₁ ∧
      f q ≤ c₁ * ∏ j ∈ S, fee U₁ α i root t₀ U Y₀ z₁ A.ζ j q) :
    lmarginal (Volume.laws w cal₀ A v L U) S f p₀ ≤
      c₁ * ∏ j ∈ S, test (tagged U q₀) (saving n) (Inflate.price n L₀) j := by
  have v₀ (g) (h : g ∈ Y₁) :
      Live F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S g z₁ := by
    obtain ⟨P,t,u,y,b,_⟩ := each g h
    exact ⟨P,t,u,y,b⟩
  apply combined r₀ pr home away v₀ scope (Inflate.stretch_pos B₁.B a σ) _ _ pay mf active
  · intro j _ t
    funext
    rw [fee,ite_eq_left t]
  exact fun _ sub _ cur => weak_section pr home away loc reg each len sub cur

end
end CoulombR12.MixedPins
