import CoulombR12.Interior.Normalize
import CoulombR12.Interior.Tonelli
import CoulombR3.Section3.SpeedTwin

/-! The constant weight on a projected internal set and its allowable loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open FirstEquality (power power_plus power_le)
open Seeds (internal Inner read)
open TreeVolume (Config)
open Restriction (localCost)
variable {ν : Ed q → Measure RoughPin} {D₀ : Finset (Ed q)} {G : Set (Inner D₀)}
    {W₀ L₀ : ℝ≥0∞} {θ : ℝ} {J₀ : ℕ}

def weight (D₀ : Finset (Ed q)) (G : Set (Inner D₀)) (W₀ : ℝ≥0∞) (u : Config (Ed q)) :=
  G.indicator (fun _ => W₀) (read D₀ u)

lemma measurable_weight (m : MeasurableSet G) :
    Measurable (weight D₀ G W₀) :=
  (measurable_const.indicator m).comp (Seeds.read_meas D₀)

lemma expense [∀ j, SigmaFinite (ν j)] (m : MeasurableSet G) :
    localCost ν D₀ (weight D₀ G W₀) = W₀ * innerLaw ν D₀ G := by
  have p : Measurable (G.indicator (fun _ => W₀)) := measurable_const.indicator m
  rw [←lintegral_indicator_const m,innerLaw,lintegral_prod _ p.aemeasurable]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro u
  change weight D₀ G W₀ (Seeds.extend D₀ (z,u)) = G.indicator (fun _ => W₀) (z,u)
  rw [weight,Seeds.read_extend]

lemma power_cost (nn : 1 ≤ (n:ℝ)) (h : A.ψ ≤ 0.00000000001) (d : v ≤ 0.00000000001)
    (vp : 0 ≤ v) (price : 10*θ+24*v*w.g ≤ Unforced.gain/2) :
    power n (-1-Unforced.gain) * power n (overhead A v) ≤ Seeds.target θ v a₀ := by
  have bound : (Specification.insideCost a₀.q a₀.J:ℝ) ≤ 2*w.g := by
    exact_mod_cast VelocityTest.inside_le a₀
  rw [←power_plus (zero_lt_one.trans_le nn)]
  apply power_le nn
  have g : 0 ≤ Unforced.gain := by norm_num [Unforced.gain]
  linarith [small h d,mul_le_mul_of_nonneg_left bound vp]

lemma pay (nn : 1 ≤ (n:ℝ)) (h : A.ψ ≤ 0.00000000001) (d : v ≤ 0.00000000001)
    (vp : 0 ≤ v) (price : 10*θ+24*v*w.g ≤ Unforced.gain/2)
    {G : Set (Inner (internal a₀))} {Y : ℝ≥0∞}
    (m : MeasurableSet G)
    (u : innerLaw (Volume.laws w cal A v L a₀.F) (internal a₀) G ≤
      power n (overhead A v) * Y * ENNReal.ofReal (Volume.ceiling w F.base A) ^ J₀)
    (b : W₀ * Y ≤ L₀ * power n (-1-Unforced.gain)) :
    localCost (Volume.laws w cal A v L a₀.F) (internal a₀) (weight (internal a₀) G W₀) ≤
      (L₀ * ENNReal.ofReal (Volume.ceiling w F.base A) ^ J₀) * Seeds.target θ v a₀ := by
  rw [expense m]
  refine (mul_le_mul_right u _).trans ?_
  calc
    _ = (W₀ * Y * power n (overhead A v)) * ENNReal.ofReal (Volume.ceiling w F.base A)^J₀ := by ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_left b (power n (overhead A v)))
      (ENNReal.ofReal (Volume.ceiling w F.base A)^J₀)
    _ = (L₀ * ENNReal.ofReal (Volume.ceiling w F.base A)^J₀) *
        (power n (-1-Unforced.gain) * power n (overhead A v)) := by ring
    _ ≤ _ := mul_le_mul_right (power_cost nn h d vp price) _

end
end CoulombR12.Interior
