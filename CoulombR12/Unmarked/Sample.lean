import CoulombR12.Unmarked.Time
import CoulombR12.Unmarked.Reference

/-! The full and reduced comparison charts agree on each physical witness. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unmarked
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

def Tests (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended)) (w : Coordinates.Range)
    (A : Graph.Settings) (Λ : Finset ℝ) (c₀ d₁ D₁ : ℝ) (m₁ : ℕ) (D Z : ℝ)
    (α : Orientation q₀) (B₁ : CoulombR12.Route.Frame H.verts a σ)
    (J₃ : SimpleGraph H.verts) (Q₁ Q₀ : Finset (Sym2 H.verts))
    (ask : GroupSystem n → Times q₀ → Prop) :=
  ∀ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (t : Times q₀), ask P t →
    ∃ x : Free n, Monitor.Stopped F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) hn hc x ∧
      (∀ i, x.val i ∈ Initial.inner F S₀ n) ∧ J₃ = graph Primitive.reduced σ A P H ∧
      (∀ v y, s(v,y) ∈ Q₁ → Chord F A hn hc B₁ Subtype.val v y) ∧
      (∀ p : H.verts → RoughPin, times (back α p) = t → ∀ v y, s(v,y) ∈ Q₀ →
        ∃ δ, ShortPath F A hn hc B₁ Subtype.val p v y δ)

def Enough (F : FlowData a σ) (S₀ : Threshold W₀ (Initial.law F.extended)) (w : Coordinates.Range)
    (A : Graph.Settings) (c₀ d₁ D₁ : ℝ) (m₁ M₀ : ℕ)
    (ask : GroupSystem n → Times q₀ → Prop) :=
  ∀ (P : GroupSystem n) (t : Times q₀), ask P t →
    Fan.AllPrefixes F A w.C (monitor F S₀ c₀ d₁ D₁ m₁ n) M₀ (history P 0)

variable (test : Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z α B₁ J₃ Q₁ Q₀ ask)
    (yes : ask P (times g₁))

include prep plan loc tree noblock a₁ yes test in
lemma sample (eq : g₁ = back α p₁) (zero : p₁ root = 0) :
    ∃ x : Free n, Sample F S₀ w A Λ c₀ d₁ D₁ m₁ M (pathTime w σ Z k b) (100*D) 2
      B₁ J₂ J₃ Q₁ Q₀ (start B₁ α i root u U Y₀) p₁ z₁ hn hc x Subtype.val := by
  subst g₁
  obtain ⟨_,_,t,h₂⟩ := plan.sector P hn hc _ yes
  obtain ⟨x,stop,core,h₃,long,short⟩ := test P hn hc _ yes
  obtain ⟨_,_,_,s,_⟩ := a₁.real.pay
  obtain ⟨_,y,h,m⟩ := s.actual
  have e := m.orbit.input.symm.trans stop.orbit.input
  have init := h.start
  rw [e] at init
  have time : ∀ j, -a ≤ ((back α p₁) j).1 := fun j =>
    (neg_le_neg prep.lim.length.symm.le).trans (t j)
  have drift := MixedPins.drift_budget prep.ready.limit.n₁
    ((Volume.top_pos w).le.trans prep.ready.lo) prep.ready.hi le_rfl
  have pins := MixedPins.valid plan.away loc a₁ time drift
  have tr := MixedPins.tracks plan.away loc a₁ prep.ready.regular.data.dp
  have me := MixedPins.measured prep.ready plan.away loc a₁ prep.delta prep.term prep.ok Primitive.full
  rw [array_back tree plan.away noblock zero] at pins tr me
  obtain ⟨date,phase⟩ := start_eq loc a₁ (p₁:=p₁) rfl
  rw [h₂,h₃]
  refine ⟨x,⟨⟨init,core,prep.delta,⟨D,Z,stop,prep.term⟩,?_,me,pins,tr⟩,?_⟩,?_,
    date,phase,long,short p₁ rfl⟩
  · exact MixedPins.layout prep.ready loc a₁ prep.delta prep.term prep.ok _
  · exact MixedPins.layout prep.ready loc a₁ prep.delta prep.term prep.ok _
  · rwa [loc.start]

end
end CoulombR12.Unmarked
