import CoulombR12.Inflate.Cover

/-! Sum over changes inside the integral. Unchanged edges pay only their reference mass. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}
open Route
open scoped Interval
variable {V : Type} [Fintype V] [DecidableEq V] {v y z : V} {p : V → RoughPin}
    {b : Frame V a T} {U : Frame.Pulses b C N} {pred : V → V} {S : Finset V}
open CoulombR3.Section3.Orbit Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {σ : V → Fin n} {i₁ j₁ : Fin n}
    {U₀ : Frame.Pulses b C n} {H : ℝ} {F : FlowData a T}

open Coordinates (Range)
open Coordinates.Range (Branch)
open TreeVolume (Ed)
variable {ν : V → Measure RoughPin} [∀ i, SigmaFinite (ν i)]
    {w : Coordinates.Range}


omit [Fintype V] in
lemma extend {c : ℝ≥0∞} {f : (V → RoughPin) → ℝ≥0∞} {s : Finset V} (h : s ⊆ S)
    (m : Measurable f) (r : ∀ p, lmarginal ν s f p ≤ c) (p : V → RoughPin) :
    lmarginal ν S f p ≤ c * ∏ i ∈ S \ s, ν i univ := by
  have e := lmarginal_union ν f m (Finset.sdiff_disjoint (t:=S) (s:=s))
  rw [Finset.sdiff_union_of_subset h] at e
  rw [e]
  refine (lmarginal_mono (g:=fun _ => c) r p).trans ?_
  unfold lmarginal
  rw [lintegral_const,Measure.pi_univ,← Finset.prod_attach (S \ s)]
  exact le_rfl

lemma sum_all (U : Frame.Pulses b C n)
    (r : ∀ s ⊆ S, ∀ p, lmarginal ν s (upper U pred s ζ) p ≤ price n L ^ s.card)
    (p : V → RoughPin) :
    lmarginal ν S (cover U pred S ζ) p ≤ ∏ i ∈ S, (price n L + ν i univ) := by
  rw [Finset.prod_add (fun _ => price n L) (fun i => ν i univ)]
  unfold lmarginal cover
  rw [lintegral_finsetSum S.powerset (f:=fun t y => upper U pred t ζ (updateFinset p S y)) (fun s _ => (upper_meas U pred s ζ).comp measurable_updateFinset)]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Finset.prod_const]
  exact extend (Finset.mem_powerset.mp hs) (upper_meas ..)
    (r s (Finset.mem_powerset.mp hs)) p

theorem integrate_all (w : Coordinates.Range) (B : VlasovBackground)
    (field : RoughSpatialField) (u : Graph.Settings) (zp : 0 < u.ζ)
    (lo : 0 ≤ min u.κ (10*u.a)) (xp : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] {S : Finset V}
      {b : Frame V u.Tbar B.T} {C : ℝ} {ν : V → Measure RoughPin}
      [∀ i, SigmaFinite (ν i)] {pred : V → V}, b.B = field →
    (∀ i ∈ S, b.edge (pred i) i) → Unspecified w B u n ν S →
    ∀ U : Frame.Pulses b C n, Measurable (cover U pred S u.ζ) ∧
      ∀ p, lmarginal ν S (cover U pred S u.ζ) p ≤ ∏ i ∈ S, (price n L + ν i univ) := by
  filter_upwards [lemma_inflate w B field u zp lo xp] with n h V _ _ S b C ν _ pred eq edge z U
  refine ⟨cover_meas ..,sum_all U fun s hs => ?_⟩
  exact (h (S:=s) (ν:=ν) (pred:=pred) eq (fun i hi => edge i (hs hi))
    (fun i hi => z i (hs hi)) U).2.1

end
end CoulombR12.Inflate
