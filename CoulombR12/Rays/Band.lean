import CoulombR12.Rays.Size

/-! On the central interval of a hard edge, the pin date stays in the permitted signed strip. The physical witness at the clipped date is within a fixed multiple of the impact distance. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rays
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
variable {C₇ : ℝ} {Z₁ : KeplerSolution}

def central (e : LocalEdge B) (M t : ℝ) := |t-centre e| ≤ M * Angles.duration e

lemma bound (p : A.Applies e) (m : central e M t)
    (q : max t 0 ≤ B.t₁) :
    B.r e.left e.right (max t 0) ≤ (A.C*(1+M)) * impact e := by
  obtain ⟨P,l,_,w,_⟩ := p
  have s : |t-P.tau| ≤ M*P.h := by rw [width_eq P l]; exact m
  have j := (mul_le_mul_of_nonneg_left
    ((PinMoment.projected t P.tau P.htau.1).trans s) P.hQ.le)
  have c : P.Q * (M * P.h) = M * P.p := by rw [Profile.h,mul_left_comm,mul_div_cancel₀ _ P.hQ.ne']
  have k := j.trans_eq c
  have z := P.upper (max t 0) ⟨le_max_right ..,q⟩
  rw [w] at z
  refine z.trans ((mul_le_mul_of_nonneg_left (add_le_add_right k _) A.Cp.le).trans_eq ?_)
  change A.C * (P.p + M * P.p) = A.C * (1+M) * P.p
  ring

lemma early (p : A.Applies e) (m : central e M t)
    (z : impact e ≤ B.N^(-(2/3:ℝ)) ∧ e.initialScale⁻¹ ≤ B.N^(1/6:ℝ))
    (v : M ≤ B.N^((1/2:ℝ)-1/3000)) : -roughDelta B.N ≤ t := by
  obtain ⟨P,l,_⟩ := p
  have y := B.hN
  have h : M*P.h ≤ roughDelta B.N := by
    rw [Profile.h,div_eq_mul_inv,l]
    calc
      _ ≤ B.N^((1/2:ℝ)-1/3000) * (B.N^(-(2/3:ℝ))*B.N^(1/6:ℝ)) :=
        mul_le_mul v (mul_le_mul z.1 z.2 (by rw [←l]; positivity [P.hQ]) (by positivity))
          (by rw [←l]; exact mul_nonneg P.p_pos.le (inv_nonneg.mpr P.hQ.le)) (by positivity)
      _ = _ := by rw [←Real.rpow_add y,←Real.rpow_add y]; unfold roughDelta; ring_nf
  rw [width_eq P l] at h
  have b : 0 ≤ centre e := P.htau.1
  linarith [(abs_le.mp (le_trans m h)).1]

end
end CoulombR12.Rays
