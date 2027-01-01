import CoulombR12.MixedPins.HardGraph

/-! Both precision levels are supported on the tree already at the projected time,
before any choice of the spatial variables in the area formula. -/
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

variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)

include r₀ r₁ delta term big ok in
theorem retained_at (e : j₂ ∈ H.coe.edgeSet) : j₂ ∈ q₀.order.forest.edgeSet := by
  by_contra h
  obtain ⟨leg,_,_,lab,r⟩ := r₁.pay
  let c := scene q₀ i v₁ t₀ U Y₀
  obtain ⟨_,p⟩ := r.gen.record.legal r.gen.sound i (putTimes q₀ v₁) t₀ U Y₀
  have len := leg.erased.len
  have j := deleted_bill (c:=c) (j₁:=j₂) e h
  rcases Finset.mem_union.mp j with l|l
  · exact recorded (c:=c) (q₀:=q₀) r₀ delta term big lab r.index p.outer l
      ((Nat.le_add_right ..).trans len)
  rcases Finset.mem_union.mp l with a|a
  · have m := r₀.regular.data.lane _ r.index lab.data (lab.tests _ r.index)
    have t : room w cal₀ A P.N := by rw [lab.data.size]; exact ok
    have t₁ : c.π.middle = some j₂ := by simpa using a
    exact cannot_choose m t big (r.extra _ t₁)
  exact recorded (c:=c) (q₀:=q₀) r₀ delta term big lab r.index p.inner a len


include r₁ in
lemma high_at (ne : i₀ ≠ j₀) (b : high l P σ A i₀ j₀) :
    hard F.base A (labels hn hc s(i₀,j₀)) := by
  obtain ⟨_,_,_,s,_⟩ := r₁.pay
  have h := (Real.rpow_le_rpow_of_exponent_le s.data.jump.one l.hard).trans_lt b
  exact h.trans_eq (Graph.reads s.data.setup s.data.stop A hn hc _ _ ne)

include r₀ r₁ in
lemma contained_at (x : H.verts) (ne : x.val ≠ i₀) (h : high l P σ A x i₀) :
    H.Adj x i₀ := by
  obtain ⟨_,_,_,s,_⟩ := r₁.pay
  have cfg := r₀.regular.data.edge s.data s.chosen
  have hi := r₀.scales.2.1.trans (Scales.at_most w _)
  have sm : 2*ε ≤ l.threshold := le_trans (by linarith only [hi,r₀.tiny,r₀.regular.reg.narrow] :
    2*ε ≤ 7/10) l.hard
  by_contra m
  have step := Restore.outside s.data cfg sm x i₀ ne (fun h => m (Restoration.in_row.mp h))
  unfold high at h
  rw [s.data.size] at h
  exact h.not_ge step

include r₀ r₁ delta term ok in
lemma forest_at (e : (graph l σ A P H).Adj x y) : q₀.order.forest.Adj x y := by
  obtain ⟨_,hn,hc,_⟩ := r₁.pay
  have ne := Subtype.val_injective.ne e.1
  exact retained_at (hn:=hn) (hc:=hc) (j₂:=s(x,y)) (r₁:=r₁) r₀ delta term ok (high_at (hn:=hn) (hc:=hc) r₁ ne e.2)
    (contained_at r₀ r₁ x ne e.2)

end
end CoulombR12.MixedPins
