import CoulombR12.Primitive.Level

/-! Signals act on one label. The omitted neighbours are allowed to include strong edges at the lower cut. -/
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

def high (l : Level) (B : GroupSystem n) (T : ℝ) (u₀ : Graph.Settings)
    (i j : Fin n) := B.N^l.threshold < bulkWeight B T u₀.A i j

def Signal (l : Level) (B : GroupSystem n) (a T C : ℝ) (u₀ : Graph.Settings)
    (i : Fin n) (g : ℝ → R3) :=
  (g = 0 ∧ ∀ j, i ≠ j → ¬ high l B T u₀ i j) ∨
  ∃ j p, i ≠ j ∧ high l B T u₀ i j ∧ Impulse B a T C i j p ∧
    g = Kick.force n T p ∧ ∀ k, i ≠ k → k ≠ j → ¬ high l B T u₀ i k

lemma Signal.int (d : Signal l B a T C u₀ i g) : Integrable g := by
  rcases d with ⟨rfl,-⟩|⟨_,_,_,_,_,rfl,_⟩
  · exact integrable_zero ..
  exact Kick.force_int ..

lemma Signal.negative (d : Signal l B a T C u₀ i g) (ht : t ≤ 0) : g t = 0 := by
  rcases d with ⟨rfl,-⟩|⟨_,_,_,_,_,rfl,_⟩
  · rfl
  unfold Kick.force
  rw [indicator_of_notMem (show t ∉ Ioc 0 T from fun m => ht.not_gt m.1)]

include h in
lemma pay (d : Impulse B a T C i j f) (ne : i ≠ j) (ht : t ∈ Icc 0 B.t₁) :
    ‖(∫ r in (0:ℝ)..t, bulkPairForce B i j r) -
      (∫ r in (0:ℝ)..t, Kick.force n T f r)‖ ≤ price l n := by
  have y := (continuousOn_bulkPairForce h.orbit ne).integrableOn_compact (μ:=volume) isCompact_Icc
  have a := y.mono_set (Ioc_subset_Icc_self (a:=(0:ℝ)) (b:=B.t₁))
  have b := a.mono_set (Ioc_subset_Ioc_right ht.2)
  have z := Kick.force_int B.N T f
  rw [←h.setup.size,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    ←integral_sub b z.integrableOn]
  apply (norm_integral_le_integral_norm _).trans
  refine (setIntegral_mono_set (a.sub z.integrableOn).norm
    (Eventually.of_forall (fun _ => norm_nonneg _))
    (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))).trans (d.close.trans ?_)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [h.setup.n₃]) (neg_le_neg l.max)

end
end CoulombR12.Primitive
