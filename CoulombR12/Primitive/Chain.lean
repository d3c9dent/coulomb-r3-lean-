import CoulombR12.Primitive.Level
import CoulombR3.Section3.KickChain

/-! Propagation along a path with a given accumulated positive-time variation. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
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
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
open PinMoment Restoration
lemma spread {k : ℕ} {L : ℝ} (p : 0 ≤ L) {r u b Y : ℝ} (d : ℕ → ℝ → ℝ) (t : ℕ → ℝ)
    (bn : 0 ≤ b) (nn : 0 ≤ Y) (a : 0 ≤ M) (fit : N ≤ 1) (h : r ∈ Icc 0 N) (g : u ∈ Icc 0 N)
    (sl : ∀ i < k, t i ∈ Icc 0 N) (cost : pathVar k t ≤ M)
    (initial : d 0 r = 0) (dp : ∀ i, ∀ r ∈ Icc 0 N, 0 ≤ d i r)
    (flow : ∀ i, ∀ r ∈ Icc 0 N, ∀ s ∈ Icc 0 N,
      d i s ≤ Real.exp (L * |s-r|) * (d i r + 2*Y))
    (cross : ∀ i < k, d (i+1) (t i) ≤ d i (t i)+b) :
    d k u ≤ Real.exp (L*(M+2))* (2*((k:ℝ)+1)*Y+k*b) := by
  let f := fun i => d i (stepTime r t i)
  have m : f 0 = 0 := initial
  have good (i) (l : i ≤ k) : stepTime r t i ∈ Icc 0 N := by
    cases i with
    | zero => exact h
    | succ i => simpa [stepTime] using sl i (by omega)
  have sep {a b : ℝ} (p : a ∈ Icc 0 N) (q : b ∈ Icc 0 N) : |a-b| ≤ 1 :=
    abs_le.mpr ⟨by linarith [p.1,q.2],by linarith [p.2,q.1]⟩
  have bound : ∑ i ∈ Finset.range k, Restoration.length r t i ≤ M+1 := by
    by_cases n : 0 < k
    · exact (duration_cost k r t).trans ((add_le_add (sep (sl 0 n) h) cost).trans_eq (add_comm ..))
    simp [show k = 0 by omega]; linarith
  have q := gronwall_chain_bound p nn k f (Restoration.length r t) (fun _ => b)
    m.ge (fun _ _ => abs_nonneg _) (fun _ _ => bn) (by
      intro i hi
      have y := flow i _ (good i hi.le) _ (sl i hi)
      rw [show f (i+1) = d (i+1) (t i) by simp [f,stepTime] ]
      exact (cross _ hi).trans (add_le_add y le_rfl))
  rw [m,zero_add,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at q
  have q' : f k ≤ Real.exp (L*(M+1))*(2*(k:ℝ)*Y+k*b) :=
    q.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left bound p)) (by positivity))
  have v := good k le_rfl
  have cap := Real.one_le_exp (mul_nonneg p (by linarith : 0 ≤ M+1))
  refine (flow k _ v u g).trans ?_
  rw [show M+2 = 1+(M+1) by ring,mul_add (L),mul_one,Real.exp_add,mul_assoc]
  apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p (sep g v))) _
    (add_nonneg (dp _ _ v) (by positivity)) (Real.exp_pos _).le
  change f k + 2*Y ≤ _
  linarith only [q',mul_le_mul_of_nonneg_right cap nn]

end
end CoulombR12.Primitive
