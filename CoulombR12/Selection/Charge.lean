import CoulombR12.Selection.Event

/-! Payment of the selected full graph from the almost-everywhere covering by tree times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Selection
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

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

open TreeVolume (project)
open MixedPins (graph)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Volume (Realizes paired tagged)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {S : Finset (Ed a₀.q)} {J₁ : Set PhasePoint}
    {v₀ : Times a₀.q} {τ : State n → ℝ} {Ω : State n → Ed a₀.q → Measure ℝ}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q}

open Plain (Compatible Dense Options Hit Joint)
open FirstEquality (Known forget boundAt)
open Draws (kernel sectionMass)
open scoped CoulombR12.Volume
variable {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}


variable (opt : Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁) (pay : Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ J₁ obs)

open FirstEquality (coefficient)
open Chords (retainedMass headCost loss treeMass clock)
open Passages.Graph (sums)

def amount (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀) (d M : ℝ) (k b g : ℕ) (H : Full n) (J : Pins.Request n)
    (x : X₀) :=
  let f := labels obs.hn (obs.hc x)
  Pins.retainedCost (flags F.base A.ψ f) (plain29 g) ((n:ℝ)^A.ζ)
    (sums F.base A f (obs.paths x).t₁) H *
  (Pins.timeProduct (Dates.draws F.base A w f M J) H).real
    (Dates.admitted F.base A w f H k b d M Z J obs.hn)

lemma cost_nn (f : Sym2 (Fin n) → LocalEdge P) (g : ℕ) :
    0 ≤ Pins.retainedCost (flags B A.ψ f) (plain29 g) ((n:ℝ)^A.ζ)
      (sums B A f P.t₁) H := by
  unfold Pins.retainedCost Pins.outerWeight
  exact mul_nonneg (by positivity) (mul_nonneg (by unfold plain29; split <;> simp)
    (capFactor_pos ..).le)

lemma amount_nn : 0 ≤ amount obs d M k b g H J x₁ :=
  mul_nonneg (cost_nn _ g) measureReal_nonneg

lemma as_mass (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (x : X₀) (a₀ : Ticket w g H) :
    ENNReal.ofReal (amount obs d M k b g H a₀.request x) =
    retainedMass F.base A w a₀.i M (labels obs.hn (obs.hc x)) H (plain29 g) 1
      (eligible obs d M k b a₀ x) := by
  have : ∀ j, IsFiniteMeasure (Dates.draws F.base A w (labels obs.hn (obs.hc x)) M a₀.request j) :=
    fun _ => Dates.fresh_finite (obs.first x).setup.toSetup F.base A w _ _ _
  unfold amount retainedMass
  dsimp only
  rw [ENNReal.ofReal_mul (cost_nn _ _),ofReal_measureReal,div_one]
  rfl

lemma head (a₀ : Ticket w g H) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    headCost B A (labels hn hc) H (plain29 g) * loss n w.ζ (omitted a₀.q).card ≤
      ENNReal.ofReal (coefficient w H g) := by
  have l : ((omitted a₀.q).card:ℝ) ≤ g := by
    exact_mod_cast (Nat.le_add_right _ _).trans_eq a₀.fixed
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  unfold headCost Chords.loss coefficient plain29
  split
  · rw [mul_one,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le y
        (mul_le_mul_of_nonneg_left l (by linarith [w.hz,w.p.hlam_pos]))) (by positivity))
  simp

lemma mass (x : X₀) :
    treeMass F.base A w a₀.i M (labels obs.hn (obs.hc x)) a₀.q (Prod.mk x.val ⁻¹' R) =
    sectionMass obs M a₀.i a₀.q R x.val := by
  have e : kernel obs M a₀.i a₀.q x.val =
      clock F.base A w a₀.i M (labels obs.hn (obs.hc x)) ∘ label a₀.q :=
    funext (Draws.assigned obs M a₀.i a₀.q x)
  rw [sectionMass,e]; rfl

include pay in
theorem charge (zeta : A.ζ = w.ζ)
    (m : accepted obs ε k a₀ x₁) (v : piece obs a₀ S J₂ J₃ L₁ x₁)
    (mr : MeasurableSet R)
    (c : Draws.covers a₀.q (source obs d M ε k b a₀ S J₂ J₃ L₁) R x₁.val) :
    ENNReal.ofReal (amount obs d M k b g H a₀.request x₁) ≤
    ENNReal.ofReal (coefficient w H g) * sectionMass obs M a₀.i a₀.q R x₁.val := by
  let E := project a₀.q ⁻¹' (Prod.mk x₁.val ⁻¹' R)
  let f := labels obs.hn (obs.hc x₁)
  have t := (pay.post x₁).1
  have h := obs.first x₁
  have u : MeasurableSet (Prod.mk x₁.val ⁻¹' R) := mr.preimage (measurable_const.prodMk measurable_id)
  have ae := Draws.time_ac h.orbit.physical t.setup (t.stop.trans F.base.hT_le_one)
    F.base A w a₀.i M H f
  have r : Pins.timeProduct (clock F.base A w a₀.i M f) H (eligible obs d M k b a₀ x₁) ≤
      Pins.timeProduct (clock F.base A w a₀.i M f) H E := by
    apply measure_mono_ae
    filter_upwards [c.filter_mono ae.ae_le] with z hz
    exact fun a => hz ⟨(x₁,z),⟨m,v,a⟩,rfl⟩
  have q := Chords.plain (E:=E) (a₀:=plain29 g) t.toSchedule a₀.slot zeta m.2.1.res u
    (fun _ h => h) (fun _ => by unfold plain29; split <;> simp)
  rw [as_mass]
  refine le_trans (mul_le_mul_right r _) (q.trans ?_)
  rw [mass]
  exact mul_le_mul_left (head a₀ obs.hn (obs.hc x₁)) _

end
end CoulombR12.Selection
