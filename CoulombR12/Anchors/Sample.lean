import CoulombR12.Anchors.Actual
import CoulombR12.Unmarked.Witness

/-! Physical witnesses including the marked rows and short paths avoiding every marked child. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Anchors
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

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags : Set (Sym2 H.verts)}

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
variable {P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}


open FirstEquality (picture snap watch code picture_meas code_meas)
open TreeVolume (Config pack Cell)
open Volume (payment Admitted weak weakFactor)
variable {u : Times q₀ → H.verts → ℝ} {R R' : Set (State n × Times q₀)}
    {f : State n × Times q₀ → ℝ≥0∞} {g : Config (Ed q₀) → ℝ≥0∞}
    {τ : State n → ℝ} {Ω : State n → Ed q₀ → Measure ℝ} {y₀ : State n}
    {S : Finset (Ed q₀)} {J₂ : SimpleGraph H.verts}

open Restriction (Source Envelope Prepared Plan Majorant)
open Measured (Data times points Band)
open scoped CoulombR12.Volume
open Volume (iid total clock)
variable {ask : GroupSystem n → Times q₀ → Prop} {c₁ : State n → ℝ≥0∞}
variable (src : Source F w cal₀ A Λ β d M ε D Z k b i J₁ q₀ m o u U Y₀ α use L τ Ω R ask)
    (env : Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g)
open MixedPins (weakPrice totalPrice equal extCost graph paid room pathTime)
variable {D₀ : Finset (Ed q₀)} {L₀ ρ₁ : ℝ} {c₂ : ℝ≥0∞}
    {p₀ : Ed q₀ → RoughPin}
    {ν : Ed q₀ → Measure RoughPin} {h : Config (Ed q₀) → ℝ≥0∞} {B₂ : ℝ≥0∞}
open Volume (laws)
open TreeVolume (integrate)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (plan : Plan F A q₀ m u U α root D₀ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)
open TreeVolume (assign plant plant_at plant_zero plant_mp incoming)
open Restriction (support)
open MixedPins (Placed array value)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {J₃ : SimpleGraph H.verts}
    {g₁ : Ed q₀ → RoughPin} {p₁ : H.verts → RoughPin}
    {E : Set (Config (Ed q₀))} {K₀ K₁ : ℝ}
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree) (away : Away α root)
    (noblock : ∀ j, ¬paired q₀ j)
    (clear : ∀ j, ¬tagged U q₀ j)
open Unmarked (back start event)
open Volume (ordinaryLaw constant extent ceiling)
open Retiming (Schedule)

open MixedPins (clockAt atRoot)
open Returns (Weights)
open Returns (Threshold)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ : ℝ} {m₁ M₀ : ℕ} {Q₀ Q₁ : Finset (Sym2 H.verts)}
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o (u (times g₁)) U Y₀ α root use L
      (times g₁) (points g₁ z₁) P hn hc)
open CoulombR12.Comparison (monitor)
open ForceTree (Chord ShortPath)
open Integrals (Sample Witnesses HasFan)


open Unmarked (Tests Enough)
open Retiming (remaining)
variable (yes : ask P (times g₁))
    (test : Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z α B₁ J₃ Q₁ (remaining B₁ (marked α U) Q₁) ask)
    (enough : Enough F S₀ w A c₀ d₁ D₁ m₁ M₀ ask)

include a₁ loc tree away in
lemma date (eq : g₁ = read α p₁) :
    (anchor B₁ α i root u U Y₀ p₁).val ≤ P.t₁ ∧
    z₁ = Primitive.phase P (B₁.root) (anchor B₁ α i root u U Y₀ p₁) := by
  have g := Unmarked.start_eq loc a₁ (Unmarked.planted tree away g₁).symm
  rw [Unmarked.start,Unmarked.planted,eq] at g
  exact g

include a₁ tree away loc in
lemma short_path (eq : g₁ = read α p₁)
    (h : ∀ p : H.verts → RoughPin, times (back α p) = times g₁ →
      ∀ v y, s(v,y) ∈ remaining B₁ (marked α U) Q₁ →
        ∃ δ, ShortPath F A hn hc B₁ Subtype.val p v y δ)
    (x y : H.verts) (e : s(x,y) ∈ remaining B₁ (marked α U) Q₁) :
    ∃ δ, ShortPath F A hn hc B₁ Subtype.val p₁ x y δ := by
  obtain ⟨δ,t⟩ := h (plant tree away g₁) (congrArg times (Unmarked.planted tree away g₁)) x y e
  refine ⟨δ,t.toChord,t.cost,?_⟩
  intro v z edge path
  have m := t.point v z edge path
  obtain ⟨j,_,rfl⟩ := loc.all away edge
  have no : ¬paired q₀ j := by
    intro h
    exact Retiming.clean e _ path (Finset.mem_image_of_mem _ ((mark j).mpr (a₁.real.pair_tag j h)))
  rw [plant_at tree away,eq,read,erase,reset,ite_eq_right no] at m
  exact m

include prep plan loc tree a₁ yes test in
lemma sample (eq : g₁ = read α p₁) (zero : p₁ root = 0)
    (real : array α i (u (times g₁)) U Y₀ g₁ = p₁) :
    ∃ x : Free n, Sample F S₀ w A Λ c₀ d₁ D₁ m₁ M (pathTime w σ Z k b) (100*D) 2
      B₁ J₂ J₃ Q₁ (remaining B₁ (marked α U) Q₁) (anchor B₁ α i root u U Y₀) p₁ z₁ hn hc x
        Subtype.val := by
  obtain ⟨_,_,t,h₂⟩ := plan.sector P hn hc _ yes
  obtain ⟨x,stop,core,h₃,long,short⟩ := test P hn hc _ yes
  obtain ⟨_,_,_,s,_⟩ := a₁.real.pay
  obtain ⟨_,y,h,m⟩ := s.actual
  have e := m.orbit.input.symm.trans stop.orbit.input
  have init := h.start
  rw [e] at init
  have time : ∀ j, -a ≤ (g₁ j).1 := fun j =>
    (neg_le_neg prep.lim.length.symm.le).trans (t j)
  have drift := MixedPins.drift_budget prep.ready.limit.n₁
    ((Volume.top_pos w).le.trans prep.ready.lo) prep.ready.hi le_rfl
  have pins := MixedPins.valid plan.away loc a₁ time drift
  have tr := MixedPins.tracks plan.away loc a₁ prep.ready.regular.data.dp
  have me := MixedPins.measured prep.ready plan.away loc a₁ prep.delta prep.term prep.ok Primitive.full
  rw [real] at pins tr me
  obtain ⟨d,p⟩ := date loc tree plan.away a₁ eq
  rw [h₂,h₃]
  refine ⟨x,⟨⟨init,core,prep.delta,⟨D,Z,stop,prep.term⟩,?_,me,pins,tr⟩,?_⟩,?_,
    d,p,long,short_path loc tree plan.away a₁ eq short⟩
  · exact MixedPins.layout prep.ready loc a₁ prep.delta prep.term prep.ok _
  · exact MixedPins.layout prep.ready loc a₁ prep.delta prep.term prep.ok _
  · rwa [loc.start]

include env prep plan loc tree test in
theorem witnesses :
    Witnesses F S₀ w A Λ c₀ d₁ D₁ m₁ M (pathTime w σ Z k b) (100*D) 2 n
      B₁ J₂ J₃ Q₁ (remaining B₁ (marked α U) Q₁) (anchor B₁ α i root u U Y₀)
      (actual α i root u U Y₀ (Restriction.support g)) := by
  rintro p z ⟨nz,zero,real⟩
  obtain ⟨P,hn,hc,d,h,_⟩ := env.witness (p:=read α p) (z:=z) (pos_iff_ne_zero.mpr nz)
  obtain ⟨x,r⟩ := sample prep plan loc tree d h test rfl zero real
  exact ⟨P,hn,hc,x,Subtype.val,r⟩

end
end CoulombR12.Anchors
