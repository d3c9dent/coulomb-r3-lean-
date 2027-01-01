import CoulombR12.Primitive.Signal
import CoulombR12.Primitive.Omit

/-! The forcing primitive, including the Kepler prediction for the unique retained partner. -/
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

include h in
theorem from_start (u : Accurate l F r₁ u₀ B) (d : Signal l B a T C u₀ i g)
    (ht : t ∈ Icc 0 B.t₁) :
    ‖bulkRemainderIntegral F.base B i ∅ t - ∫ r in (0:ℝ)..t, g r‖ ≤ cost l r₁ n := by
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val B.t₁ B := h.orbit
  have p := price_nn (n:=n) l
  unfold cost
  rcases d with ⟨rfl,e⟩|⟨j,y,ne,gt,pred,rfl,outer⟩
  · have v := omitted h u (i:=i) (Finset.empty_subset _) (fun j ne _ =>
      not_lt.mp (e j ne)) ht
    simp only [Pi.zero_apply,intervalIntegral.integral_zero,sub_zero]
    exact v.trans (mul_le_mul_of_nonneg_right (by linarith) p)
  have hn : 1 ≤ B.N := by linarith [h.setup.n₃]
  have jn : j ∈ near r₁ u₀ T B i := mem_near.mpr ⟨ne,
    (Real.rpow_le_rpow_of_exponent_le hn
      (show r₁.β ≤ l.threshold by linarith [l.hard,r₁.hβγ,r₁.hγ])).trans_lt gt⟩
  have s := omitted h u (Finset.singleton_subset_iff.mpr jn)
    (fun k m q => not_lt.mp (outer k m (fun a => q (Finset.mem_singleton.mpr a)))) ht
  have e := bulkRemainderIntegral_eq_add_of_subset sys i
    (Finset.empty_subset {j}) (by simpa using ne) ht
  simp only [Finset.notMem_empty,not_false_eq_true,Finset.filter_true,Finset.sum_singleton] at e
  rw [e,add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add s (pay (l:=l) h pred ne ht)).trans
    (le_of_eq (by ring)))

end
end CoulombR12.Primitive
