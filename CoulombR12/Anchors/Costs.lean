import CoulombR12.Anchors.Bridge
import CoulombR12.Unmarked.Witness

/-! Bound the discarded restrictions uniformly in both kinds of marks using their true dyadic shells. -/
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

def price (N : ℝ) := ENNReal.ofReal (N^(1.35:ℝ))

def Costs (F : FlowData a σ) (cal : Calibration F.base) (A : Graph.Settings)
    (n : ℕ) : Prop :=
  (∀ Q : ℝ, 0 < Q → (n:ℝ)^(-(1/3:ℝ)) ≤ 2*Q →
    (ENNReal.ofReal (σ+a))⁻¹ * ENNReal.ofReal (n * Volume.flat F.base A n Q) ≤ price n) ∧
  ∀ h : ℝ, 1 ≤ 2*h → ENNReal.ofReal (Volume.separateFactor cal A n h) ≤ price n

lemma paired_rate {N Q : ℝ} (P : 0 < σ+a) (np : 0 < N)
    (p : 0 < Q) (b : N^(-(1/3:ℝ)) ≤ 2*Q)
    (c : 2/(σ+a) * N^(1+Graph.inflation B A.ψ+1/3) ≤ N^(1.35:ℝ)) :
    (ENNReal.ofReal (σ+a))⁻¹ * ENNReal.ofReal (N * Volume.flat B A N Q) ≤ price N := by
  rw [←ENNReal.ofReal_inv_of_pos P,←ENNReal.ofReal_mul (inv_nonneg.mpr P.le)]
  unfold price
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ c
  have m : Q⁻¹ ≤ 2*N^(1/3:ℝ) := by
    rw [Real.rpow_neg np.le] at b
    rw [inv_le_iff_one_le_mul₀ p]
    have e := (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos np (1/3:ℝ))).mp b
    convert e using 1
    ring
  rw [Real.rpow_add np,Real.rpow_add np,Real.rpow_one,Volume.flat,div_eq_mul_inv]
  calc
    _ = (σ+a)⁻¹*N*N^(Graph.inflation B A.ψ)*Q⁻¹ := by ring
    _ ≤ (σ+a)⁻¹*N*N^(Graph.inflation B A.ψ)*(2*N^(1/3:ℝ)) :=
      mul_le_mul_of_nonneg_left m (by positivity)
    _ = _ := by ring

lemma costs (F : FlowData a σ) (cal : Calibration F.base) (A : Graph.Settings)
    (small : Graph.inflation F.base A.ψ ≤ Initial.ud/4) :
    ∀ᶠ n : ℕ in atTop, Costs F cal A n := by
  have p := add_pos (F.ha.trans_le F.haT) F.ha
  have t := cal.lp
  have u := A.ap
  have s : 1+Graph.inflation F.base A.ψ+1/3 < 1.35 := by
    norm_num [Initial.ud] at small; linarith only [small]
  have h : Graph.inflation F.base A.ψ < 1.35 := by linarith only [s]
  have d := PinMoment.log_budget h (by positivity : 0 ≤ 4*A.A/cal.lower) 1
  filter_upwards [Fan.absorb (2/(σ+a)) s, tendsto_natCast_atTop_atTop.eventually d,
    eventually_ge_atTop 3] with n g e j
  have y : 3 ≤ (n:ℝ) := by exact_mod_cast j
  refine ⟨fun Q r m => paired_rate p (by linarith only [y]) r m g,?_⟩
  intro z r
  rw [pow_one] at e
  exact ENNReal.ofReal_le_ofReal ((Measured.separate_le cal A y r).trans e)

variable (ready : Costs F cal₀ A n)
include prep a₁ ready in
lemma crude_le (j : Ed q₀) (t : tagged U q₀ j) : crude a σ cal₀ A L U j ≤ price n := by
  unfold crude
  split
  · exact ready.1 _ (L.pos j) (a₁.bounds t).1
  next h =>
    exact ready.2 _ (a₁.height prep.ready.toFrame t h).2

include prep a₁ ready in
lemma bill_le : bill a σ cal₀ A L U ≤ price n ^ (marks q₀ U).card := by
  have g : ∏ j ∈ marks q₀ U, crude a σ cal₀ A L U j = bill a σ cal₀ A L U := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ h
    have t := (mark j).not.mp h
    simp [crude,t,mt (a₁.real.pair_tag j) t]
  rw [←g,←Finset.prod_const]
  exact Finset.prod_le_prod fun j h => crude_le prep a₁ ready j ((mark j).mp h)

end
end CoulombR12.Anchors
