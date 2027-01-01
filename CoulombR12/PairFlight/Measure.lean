import CoulombR12.PairFlight.Delay

/-! The returning child has a small section at fixed parent, including negative times and small measuring velocities. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit Pass gate clamp delay sweep narrow wide)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ : Measure R3} {U : Set RoughPin}
    (pn : Sizes F w Z α k b l n)
open FineGate
open Triangle (cut bad pay common)
open ChordData (sharp)
variable (late : ChordData.Late P i j e)
    (sm : Smooth F w P i (boxScaleP0 n α))
    (bd : Fit P T (spanR F.base w.β))
    (m₀ : P.t₁ ≤ Q.t₁)
    (x₀ : Near P Q j (sharp n))
    (init : history P 0 i ∈ Initial.inner F S n)
    (pre : (gate chk m).Prefix (clamp Q j) 0 V Q.t₁)
    (te : EqOn V (Q.x j) (Icc 0 Q.t₁))

variable [IsProbabilityMeasure μ] {E : Set RoughPin}
    (f : E → GroupSystem n)
    (u : ∀ e : E, Row chk w cal α m i j (f e) e.val)
    (same : ∀ e v : E, Near (f e) (f v) j (sharp n))

include pn u same in
theorem measure (rp : 0 < R) :
    FreePin.ref a T R μ E ≤ Triangle.pay F w cal D R n := by
  apply ChordFlight.past _ _ (fun e => (f e).t₁)
  intro i₀
  obtain ⟨V,c,z,t,r⟩ := (u i₀).gate
  obtain ⟨Y,p,l₀⟩ := (u i₀).track
  let G := bad w chk m (clamp (f i₀) j) Y V
  have sub : {x | ∃ e : E, e.val = x ∧ (f e).t₁ ≤ (f i₀).t₁} ⊆
      cut n ∪ (Fork.launch ⁻¹' G ∩ Route.phys T) := by
    rintro _ ⟨e,rfl,h⟩
    by_cases b : e.val ∈ cut n
    · exact .inl b
    have d := Triangle.clear pn.nn (u e).reading b
    obtain ⟨s,hs,v,hs'⟩ := (u e).again e.val.1
    exact .inr ⟨.inr (enter pn d (u e).free (u e).bd h (same e i₀) (u e).init r t hs hs' v),
      ⟨d.time.1,d.time.2.trans (u e).bd.1.2⟩,trivial⟩
  have one := zero_lt_one.trans_le pn.nn
  have early := Route.early_cost ((Primitive.center F).1.trans F.origin.2) rp
    (ChordData.slow_pos one) (Real.rpow_le_one_of_one_le_of_nonpos pn.nn (by norm_num)) μ
  have shot := (RepeatMeasure.project rp a T μ G).trans
    (Triangle.bill pn.nn rp (FineGate.clamp_cont (u i₀).ph j) p c z)
  exact (measure_mono sub).trans ((measure_union_le ..).trans
    (add_le_add (early.trans le_self_add) shot))

end
end CoulombR12.PairFlight
