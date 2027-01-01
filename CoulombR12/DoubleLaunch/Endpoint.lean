import CoulombR12.DoubleLaunch.Restrict

/-! The second launch on one branch satisfies the uniform speed and target requirements of the branch estimate. -/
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

def bound (G : Density T) (D R : ℝ) := D+R+G.M*T+R+G.M*T

lemma larger (G : Density T) (tn : 0 ≤ T) (D : ℝ) (rp : 0 < R) : D ≤ bound G D R := by
  have q := mul_nonneg G.m_nonneg tn
  unfold bound
  linarith

def endpoint (G : Density T) (tn : 0 ≤ T) (g : Fork.Parent T D Y) (rp : 0 < R) :
    Branch.End T (bound G D R) :=
  ⟨G.move 0,fun t => (Y t).1,fun _ h => G.move_preserves (left_mem_Icc.mpr tn) h,
    fun u hu t ht => (SlowLaunch.speed g u hu t ht).trans
      (mul_le_mul_of_nonneg_right (larger G tn D rp) (abs_nonneg _))⟩

lemma finish (G : Density T) (tn : 0 ≤ T) (h : Fork.Parent T D X) (g : Fork.Parent T D Y)
    (rp : 0 < R) (m : (e,f) ∈ hit true G X Y R r) :
    fly G (fly G X e) f 0 ∈ (endpoint G tn g rp).ok r := by
  obtain ⟨⟨i,k⟩,⟨j,l⟩,t,ht,h₀⟩ := m
  have d : ‖(X e.1 + e.2).2‖ ≤ D+R :=
    (norm_add_le ..).trans (add_le_add (h.speed _ i) k)
  have c : ‖(fly G X e f.1 + f.2).2‖ ≤ D+R+G.M*T+R :=
    (norm_add_le ..).trans (add_le_add (G.speed i j d) l)
  have b (s : ℝ) (hs : s ∈ Icc 0 T) :
      (endpoint G tn g rp).Φ s (fly G (fly G X e) f 0) = fly G (fly G X e) f s :=
    G.move_comp j (left_mem_Icc.mpr tn) hs _
  refine ⟨fun s hs => ?_,fun u hu v hv => ?_,t,ht,?_⟩
  · rw [b s hs]
    exact G.speed j hs c
  · dsimp only
    rw [b u hu,b v hv,←dist_eq_norm]
    exact G.pos_dist j hv hu c
  rw [b t ht,←dist_eq_norm]
  exact h₀

theorem admits (G : Density T) (ap : 0 ≤ a) (tn : 0 ≤ T)
    (h : Fork.Parent T D X) (g : Fork.Parent T D Y) (rp : 0 < R) (r : ℝ) :
    Branch.Admits (Window.canonical G) a T (bound G D R) R r (hit true G X Y R r) := by
  refine ⟨fun e m => ⟨Icc_subset_Icc (neg_nonpos.mpr ap) le_rfl m.1.1,
    Icc_subset_Icc (neg_nonpos.mpr ap) le_rfl m.2.1.1,m.1.2⟩,?_⟩
  intro x s hs
  refine ⟨chain G X x hs,fun t ht => ⟨endpoint G tn g rp,fun v m => ?_⟩⟩
  rw [chain_eq G X x ap hs ht m.1.1.1 m.2.1.1.1]
  exact finish G tn h g rp m

end
end CoulombR12.DoubleLaunch
