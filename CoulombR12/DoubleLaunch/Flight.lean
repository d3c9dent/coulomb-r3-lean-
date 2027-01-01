import CoulombR12.Triangle.Rate
import CoulombR12.Route.Positive
import CoulombR12.Route.Signed
import CoulombR12.Route.Admit

/-! A closed set of two readings for fixed parent paths, covering both the chain and the fork. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DoubleLaunch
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
open FineGate (Sizes Fit far margin margin₂)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ ν : Measure R3} {U : Set (RoughPin × RoughPin)}
    {z : Fin n} {f : RoughPin} {u : ℝ}
    {line : Bool} {G : Density T}

def fly (G : Density T) (X : ℝ → PhasePoint) (e : RoughPin) (t : ℝ) :=
  G.move e.1 t (X e.1 + e.2)

def follow (line : Bool) (G : Density T) (X Y : ℝ → PhasePoint) (e : RoughPin) :=
  if line then fly G X e else Y

def target (line : Bool) (G : Density T) (X Y : ℝ → PhasePoint) (e : RoughPin) :=
  if line then Y else fly G X e

def miss (line : Bool) (G : Density T) (X Y : ℝ → PhasePoint) (v : RoughPin × RoughPin) (t : ℝ) :=
  dist (fly G (follow line G X Y v.1) v.2 t).1 (target line G X Y v.1 t).1

def Valid (T R : ℝ) (e : RoughPin) := e.1 ∈ Icc 0 T ∧ ‖e.2.2‖ ≤ R

def hit (line : Bool) (G : Density T) (X Y : ℝ → PhasePoint) (R p : ℝ) :=
  {v : RoughPin × RoughPin | Valid T R v.1 ∧ Valid T R v.2 ∧
    ∃ t ∈ Icc 0 T, miss line G X Y v t ≤ p}

lemma fly_cont {E : Type*} [TopologicalSpace E] {X : E → ℝ → PhasePoint}
    {e : E → RoughPin} {t : E → ℝ} (h : Continuous e)
    (g : Continuous (fun i => X i (e i).1)) (b : Continuous t) :
    Continuous (fun i => fly G (X i) (e i) (t i)) :=
  G.move_cont h.fst b (g.add h.snd)

lemma miss_cont (G : Density T) (line : Bool) (h : Continuous X) (g : Continuous Y) :
    Continuous (fun q : (RoughPin × RoughPin) × ℝ => miss line G X Y q.1 q.2) := by
  unfold miss
  apply Continuous.dist
  · apply Continuous.fst
    apply fly_cont continuous_fst.snd _ continuous_snd
    cases line
    · exact g.comp continuous_fst.snd.fst
    exact fly_cont continuous_fst.fst (h.comp continuous_fst.fst.fst) continuous_fst.snd.fst
  apply Continuous.fst
  cases line
  · exact fly_cont continuous_fst.fst (h.comp continuous_fst.fst.fst) continuous_snd
  exact g.comp continuous_snd

lemma closed (line : Bool) (G : Density T) (h : Continuous X) (g : Continuous Y) (R p : ℝ) :
    IsClosed (hit line G X Y R p) := by
  let B := {v : RoughPin | Valid T R v}
  have c : IsClosed B := (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le continuous_snd.snd.norm continuous_const)
  let A := {q : (RoughPin × RoughPin) × Icc (0:ℝ) T | miss line G X Y q.1 q.2 ≤ p}
  let w (q : (RoughPin × RoughPin) × Icc (0:ℝ) T) := (q.1,q.2.val)
  have v : Continuous w := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have u₀ : IsClosed {q : (RoughPin × RoughPin) × ℝ | miss line G X Y q.1 q.2 ≤ p} :=
    isClosed_le (miss_cont G line h g) continuous_const
  have d : IsClosed A := u₀.preimage v
  have u : hit line G X Y R p = (B ×ˢ B) ∩ Prod.fst '' A := by
    ext v
    constructor
    · rintro ⟨i,j,t,b,r⟩
      exact ⟨⟨i,j⟩,(v,⟨t,b⟩),r,rfl⟩
    rintro ⟨⟨i,j⟩,⟨_,t⟩,r,rfl⟩
    exact ⟨i,j,t,t.property,r⟩
  rw [u]
  exact (c.prod c).inter (isClosedMap_fst_of_compactSpace _ d)

end
end CoulombR12.DoubleLaunch
