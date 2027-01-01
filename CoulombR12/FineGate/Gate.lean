import CoulombR12.AnchorPath.Family
import CoulombR12.Comparison.Observed
import CoulombR12.Probe.Direct

/-! Use the fine stopping test on the actual launch vertex with zero transfer drift. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FineGate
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
variable {n k m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    (chk : Check F S c d D 0 n)
    (tr : Stopped F w A D₀ Z Λ (monitor F S c d D m n) hn hc x)
    (repr : Represents F k D m) (gr : Grouped F k P H)

def gate (chk : Check F S c d D 0 n) (m : ℕ) : Gate F.toDensity :=
  ⟨region F S c n 2,region F S c n 2,Comparison.bound F c,d,D,m,fine n,
    fine n,0,tolerance n,Comparison.range F S chk.cp n 2 (by decide),chk.dn,
    Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl,Real.rpow_nonneg (Nat.cast_nonneg n) _,chk.lag,
    fun z h w u => by
      rw [mul_zero] at u
      rwa [dist_le_zero.mp u],
    by simp⟩

include chk in
theorem initial {z v : PhasePoint} (hv : v ∈ Initial.inner F S n)
    (h : dist z v ≤ Comparison.error n) :
    z ∈ (gate chk m).inner := by
  have y := Comparison.padded F S chk.initial hv h
  have a := y (mem_closedBall_self (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)) _))
  exact S.next_layer a (by rw [dist_self];exact (add_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans chk.initial)

def clamp (P : GroupSystem n) (i : Fin n) (t : ℝ) := history P (max 0 (min t P.t₁)) i

lemma clamp_eq (i : Fin n) (h : t ∈ Icc 0 P.t₁) : clamp P i t = history P t i := by
  simp [clamp,min_eq_left h.2,max_eq_right h.1]

lemma clamp_cont (p : Physical P) (i : Fin n) : Continuous (clamp P i) := by
  have c : Continuous (fun t : ℝ => max 0 (min t P.t₁)) := by fun_prop
  have a : ContinuousOn (fun t => history P t i) (Icc 0 P.t₁) := by
    rw [←p.zero]
    exact (P.hx_cont i).prodMk (P.hv_cont i)
  exact a.comp_continuous c (fun t => ⟨le_max_left ..,max_le p.nn (min_le_right ..)⟩)

end
end CoulombR12.FineGate
