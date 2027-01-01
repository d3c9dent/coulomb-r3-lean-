import CoulombR12.Ranks.Holder
import CoulombR12.Stamped.Payment

/-! One common finite exponential factor for both estimates and both rough reference systems. -/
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

def top (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ) :=
  max (Restriction.rootMax w F.base) <| max (ENNReal.ofReal (ceiling w F.base A)) <|
    max (ENNReal.ofReal (Integrals.factor F C (ceiling w F.base A)))
      (ENNReal.ofReal (Integrals.factor F C (Anchors.bound F w A C)))

lemma top_fin (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ) :
    top F w A C ≠ ⊤ := by
  exact (max_lt (lt_top_iff_ne_top.mpr (Restriction.rootMax_fin w F.base))
    (max_lt ENNReal.ofReal_lt_top (max_lt ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))).ne

lemma top_one (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ) :
    1 ≤ top F w A C := (le_max_left ..).trans (le_max_left ..)

lemma edge_card (q : Branch H) : q.tree.edgeFinset.card = Fintype.card (Ed q) := by
  simp [Ed,SimpleGraph.edgeFinset]

lemma cost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ)
    (q : Branch H) (U : Set (Sym2 (Fin n))) (S : Finset (Ed q)) :
    volume (Restriction.ball w F.base) * ordinaryCost w F.base A q U S ≤
      top F w A C ^ (Fintype.card (Ed q)+1) * Measured.saving n ^ Stamped.taxes q U S := by
  have h : volume (Restriction.ball w F.base) ≤ top F w A C :=
    (le_max_right ..).trans (le_max_left ..)
  have m : ENNReal.ofReal (ceiling w F.base A) ≤ top F w A C :=
    (le_max_left ..).trans (le_max_right ..)
  rw [ordinaryCost,pow_succ]
  exact (mul_le_mul' h (mul_le_mul_right (pow_le_pow_left' m _) _)).trans_eq (by ring)

variable (n₃ : 3 ≤ (n:ℝ)) (l : 1 ≤ L₀)
    (no : ∀ j, paired q₀ j → tagged U q₀ j)

include prep covered n₃ l no in
lemma lower :
    volume (Restriction.ball w F.base) * Restriction.outside (laws w cal₀ A v L U) U ∅ S L₀ ≤
      top F w A C ^ (Fintype.card (Ed q₀)+1) := by
  have y := Stamped.unstamped (L:=L) prep covered n₃ l no
  exact ((mul_le_mul_right y _).trans (cost F w A C q₀ U S)).trans
    (mul_le_of_le_one_right' (price_one prep.ready.limit.n₁ _))

lemma upper (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (C : ℝ)
    (q : Branch H) {K : ℝ} (h : K = ceiling w F.base A ∨ K = Anchors.bound F w A C) :
    ENNReal.ofReal (Integrals.factor F C K) ^ q.tree.edgeFinset.card ≤
      top F w A C ^ (Fintype.card (Ed q)+1) := by
  have e : ENNReal.ofReal (Integrals.factor F C K) ≤ top F w A C := by
    rcases h with rfl|rfl
    · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
    exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  rw [edge_card]
  exact (pow_le_pow_left' e _).trans (pow_le_pow_right' (top_one ..) (Nat.le_succ _))

include covered in
lemma count : Stamped.taxes q₀ U S = (marks q₀ U).card := by
  unfold Stamped.taxes Stamped.count marks
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨by simpa using covered j h,h⟩⟩

end
end CoulombR12.Ranks
