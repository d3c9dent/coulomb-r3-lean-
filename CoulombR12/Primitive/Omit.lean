import CoulombR12.Primitive.Bulk

/-! Every subset of strong neighbours containing all above the chosen threshold has a small remainder. -/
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
theorem omitted (u : Accurate l F r₁ u₀ B) {Y : Finset (Fin n)}
    (sub : Y ⊆ near r₁ u₀ T B i)
    (light : ∀ j, i ≠ j → j ∉ Y → bulkWeight B T u₀.A i j ≤ B.N^l.threshold)
    (ht : t ∈ Icc 0 B.t₁) :
    ‖bulkRemainderIntegral F.base B i Y t‖ ≤ (1+2*bulkK0 r₁.β)*price l n := by
  have ni : i ∉ near r₁ u₀ T B i := fun k => (mem_near.mp k).1 rfl
  let E := (near r₁ u₀ T B i).filter (fun j => j ∉ Y)
  have sE : E ⊆ near r₁ u₀ T B i := Finset.filter_subset ..
  have no : i ∉ E := fun z => ni (sE z)
  have m : (E.card:ℝ) ≤ 2*bulkK0 r₁.β := by
    exact_mod_cast (Finset.card_le_card sE).trans (u.card _).le
  have z := norm_integral_bulkPairForce_sum_le h.orbit i E no ht.1 ht.2
  have b (j) (hj : j ∈ E) := (mem_near.mp (sE hj)).1
  have p := z.trans (Finset.sum_le_card_nsmul _ _ _ fun j hj =>
    u.trace i j (b j hj) (light j (b j hj) (Finset.mem_filter.mp hj).2) t ht)
  rw [nsmul_eq_mul] at p
  rw [bulkRemainderIntegral_eq_add_of_subset (B:=F.base) h.orbit i sub ni ht,add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add (u.rem i t ht)
    (p.trans (mul_le_mul_of_nonneg_right m (price_nn _))))

end
end CoulombR12.Primitive
