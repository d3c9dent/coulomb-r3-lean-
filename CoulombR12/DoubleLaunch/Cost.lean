import CoulombR12.DoubleLaunch.Endpoint

/-! Uniform estimate for the two geometries with both parent paths independent of the integrated readings. -/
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

lemma fork_child (G : Density T) (X : ℝ → PhasePoint) (e : RoughPin) (t : ℝ) :
    Fork.child G X e.2.1 (Fork.launch e) t = fly G X e t := by
  simp only [Fork.child,Fork.base,Fork.launch,fly,Prod.mk_add_mk,add_zero]
  rfl

lemma fork_visit (G : Density T) (X Y : ℝ → PhasePoint) (R p : ℝ) :
    hit false G X Y R p ⊆ Fork.visits G X Y R p := by
  rintro ⟨e,f⟩ ⟨⟨j,k⟩,⟨l,m⟩,t,ht,u⟩
  refine ⟨t,⟨⟨j,norm_nonneg _,k⟩,⟨l,norm_nonneg _,m⟩⟩,ht,?_⟩
  change dist (Fork.child G X e.2.1 (Fork.launch e) t).1
    (Fork.child G Y f.2.1 (Fork.launch f) t).1 ≤ p
  rw [fork_child,fork_child,dist_comm]
  exact u

def Estimate (F : FlowData a T) (D R K : ℝ) :=
  ∀ (line : Bool) ⦃X Y : ℝ → PhasePoint⦄, Fork.Parent T D X → Fork.Parent T D Y →
    ∀ μ ν : Measure R3, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      ∀ p : ℝ, 0 < p → p ≤ 1 → p ≤ T →
      ((FreePin.ref a T R μ).prod (FreePin.ref a T R ν)) (hit line F.toDensity X Y R p) ≤
        ENNReal.ofReal (K*p^(0.01:ℝ))

theorem estimate (F : FlowData a T) (dn : 0 ≤ D) (rp : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ Estimate F D R K := by
  have tp := F.ha.trans_le F.haT
  obtain ⟨c,c₀,u⟩ := Fork.pins F.toDensity tp dn rp
  obtain ⟨d,_,v⟩ := Branch.same_branch (Tree.regular F.toDensity F.ha.le tp.le)
    rp (dn.trans (larger F.toDensity tp.le D rp))
  refine ⟨max c d,c₀.trans_le (le_max_left ..),?_⟩
  intro line X Y h g μ ν i j p pp pu pt
  have f := (closed line F.toDensity h.cont g.cont R p).measurableSet
  cases line
  · let E := hit false F.toDensity X Y R p
    have s : E ⊆ Route.live T := fun _ m => ⟨⟨m.1.1,trivial⟩,⟨m.2.1.1,trivial⟩⟩
    have q := Measure.le_iff'.mp (Route.signed_both a T rp μ ν) E
    rw [Measure.restrict_apply' (Route.live_meas T),inter_eq_self_of_subset_left s] at q
    exact (q.trans (u h g μ ν i j p pp pu pt E f (fork_visit ..))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  exact (v p pp pu μ ν i j _ f (admits F.toDensity F.ha.le tp.le h g rp p)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

end
end CoulombR12.DoubleLaunch
