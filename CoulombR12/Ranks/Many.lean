import CoulombR12.Ranks.One

/-! All rank regimes on one tree, with and without a positive number of marked pins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ranks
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
    (plan : Plan F A q₀ m u U α root ∅ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)

open TreeVolume (stamp bridges)
open Restriction (localCost margin)
open Volume (ordinaryLaw ceiling)
open Counting (feasible prob Tags)

variable (within₀ : Stamped.Within σ P₁ q₀ ask)
open TreeVolume (infR spanR)

variable (covered : Stamped.Covers q₀ U ∅ S)

open FirstEquality (power power_nn power_le power_plus power_times power_zero power_one omitted)
open Initial (ud)
open CoulombR12.Tree (d₀ reserve)
open Anchors (marks)
open Stamped (ordinaryCost stampedCost)
open Volume (extent)
open MixedPins (Placed)
variable {W₀ : Returns.Weights} {g₀ M₀ m₁ : ℕ} {S₀ : Returns.Threshold W₀ (Initial.law F.extended)}
    {B₁ : CoulombR12.Route.Frame H.verts a σ} {J₃ : SimpleGraph H.verts}
    {c₀ d₁ D₁ : ℝ} {Q₁ : Finset (Sym2 H.verts)} {V₀ : ℝ≥0∞}

open Unmarked (Tests)
open Retiming (remaining)
open Restriction (factor)
open ForceTree (window)
variable (n₃ : 3 ≤ (n:ℝ)) (l₀ : 1 ≤ L₀)
    (no : ∀ j, paired q₀ j → tagged U q₀ j)
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree)
    (large : extent w F.base ≤ window F C)
    (field : B₁.B = Window.canonical F.toDensity)
    (basic : Short.Estimates.{0} F S₀ cal₀ w A c₀ d₁ D₁ m₁ C (Primitive.cap F C)
      (window F C) (Volume.constant w F.base A) (ceiling w F.base A) 3 (ForceTree.region F C) n)
    (budget : Short.Estimates.{0} F S₀ cal₀ w A c₀ d₁ D₁ m₁ C (Primitive.cap F C)
      (window F C) (Anchors.density F w A C) (Anchors.bound F w A C) 3 (ForceTree.region F C) n)
    (kp : 1 ≤ B₁.G.edgeFinset.card)
    (small : w.β ≤ Fan.β₀/4000)
    (test : Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z α B₁ J₃ Q₁ (remaining B₁ (Anchors.marked α U) Q₁) ask)
    (fans : Unmarked.Enough F S₀ w A c₀ d₁ D₁ m₁ M₀ ask)
    (vis : Anchors.Visible F A α B₁ U Q₁ ask)
    (ready : Anchors.Costs F cal₀ A n)
    (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f) (le : ∀ y, f y ≤ 1)

variable (big : Enough r)
    (rank : g₀ = Q₁.card + (marks q₀ U).card)

include src prep plan covered n₃ l₀ no loc tree large field budget kp small test fans vis
    ready mt mr mf le big in
lemma many (h : limit r M₀ ≤ Q₁.card + (marks q₀ U).card) (t : (marks q₀ U).card < minimum) :
    payment F.base Ω R f ≤ total F w A Z v C k b q₀ * power n (-40) := by
  have a := Anchors.high src prep plan loc tree test fans vis small large field budget kp
    (show (marks q₀ U).card ≤ 2*minimum by omega) big.pos (pack h t) ready mt mr mf le
  rw [total,mul_assoc]
  exact a.trans (mul_le_mul_right (few prep.ready.limit.n₁ (lower prep covered n₃ l₀ no)
    big t (upper F w A C q₀ (.inr rfl))) _)

include src prep plan covered n₃ l₀ no loc tree large field basic budget kp small test fans vis
    ready mt mr mf le big rank in
theorem by_rank :
    payment F.base Ω R f ≤ total F w A Z v C k b q₀ * power n (-saved r M₀ g₀) := by
  by_cases z : g₀ = 0
  · exact direct src prep plan covered n₃ l₀ no mt mr mf le (.inl z)
  by_cases e : minimum ≤ (marks q₀ U).card
  · exact direct src prep plan covered n₃ l₀ no mt mr mf le (.inr (.inr e))
  by_cases t : g₀ < limit r M₀
  · by_cases m : (marks q₀ U).card = 0
    · rw [saved,ite_eq_right z,ite_eq_left t]
      exact one src prep plan covered n₃ l₀ no loc tree large field basic kp test mt mr mf le
        m (by omega)
    exact direct src prep plan covered n₃ l₀ no mt mr mf le (.inr (.inl ⟨t,Nat.pos_of_ne_zero m⟩))
  rw [saved,ite_eq_right z,ite_eq_right t]
  exact many src prep plan covered n₃ l₀ no loc tree large field budget kp small test fans vis
    ready mt mr mf le big (by omega) (lt_of_not_ge e)

end
end CoulombR12.Ranks
