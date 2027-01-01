import CoulombR12.Monitor.Second

/-! A continuous test plus the closed condition that the minimum lag
has elapsed gives exactly the secondary threshold, including equality. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets}

open FirstEquality
open Stop (Gauge Detect Pairs asEdge fixed_pair)
variable {Q₀ : Free n → GroupSystem n} {e₀ : (x : Free n) → LocalEdge (Q₀ x)}
    {t₀ : Free n → ℝ} {ℓ : ℝ}


lemma date {X : Type} [MeasurableSpace X] : Gauge T (fun _ : X => fun t => t) :=
  ⟨fun _ => continuousOn_id,fun _ m _ => m⟩

namespace Survey
variable (h : Survey F u Q₀)
include h

lemma threshold (v : Fixed e₀) (p : 0 < ℓ) (k : ℓ ≤ T) {M : Free n → ℝ → ℝ}
    (mg : Gauge T M) (c : ℝ) :
    Detect T (fun x t => (Q₀ x).N^c ≤ M x t * again (e₀ x) ℓ t) := by
  refine (((Gauge.const ℓ).le date).both
    ((Gauge.fixed (h.numbers.pow_const c)).le (mg.mul (h.delayed v p k)))).congr ?_
  intro x t u
  rcases lt_or_ge t ℓ with z|z
  · have d : again (e₀ x) ℓ t = 0 := ((trace (h.setup x).h0 (e₀ x)).crop (h.mem x u)).zero_of_early z
    simp only [z.not_ge,false_and,d,mul_zero,not_le.mpr (Real.rpow_pos_of_pos (Q₀ x).hN c)]
  simp only [z,true_and,max_eq_right z]

lemma secondary_detect (v : Fixed e₀) (p : 0 < ℓ) (k : ℓ ≤ T) (c : ℝ) :
    Detect T (fun x t => (Q₀ x).N^c ≤ again (e₀ x) ℓ t) :=
  (h.threshold v p k (Gauge.const 1) c).congr fun _ _ _ => by rw [one_mul]

lemma double_detect (v : Fixed e₀) (p : 0 < ℓ) (k : ℓ ≤ T) (c : ℝ) :
    Detect T (fun x t => (Q₀ x).N^c ≤ top (e₀ x) t * again (e₀ x) ℓ t) :=
  h.threshold v p k (h.peak_read v) c

lemma adjacent (i : Pairs n) (c : ℝ) :
    Detect T (fun x => neighbor (asEdge (h.one x) i) T u.Tbar u.A ((Q₀ x).N^c)) := by
  have v : Detect T (fun x t => ∃ j : Pairs n, Stop.meet i j ∧
      (Q₀ x).N^c ≤ wt (asEdge (h.one x) j) T u.Tbar u.A t) :=
    Detect.take fun j _ => (Gauge.fixed (h.numbers.pow_const _)).le (h.physical (fixed_pair h.one j))
  refine v.congr ?_
  intro x t _
  constructor
  · rintro ⟨j,m,g⟩
    exact ⟨_,(Stop.meet_iff _ i j).mp m,g⟩
  rintro ⟨e,m,g⟩
  exact ⟨⟨e.val,e.property.1⟩,(Stop.meet_iff _ i _).mpr m,g⟩

lemma big (i : Pairs n) (c : ℝ) :
    Detect T (fun x => large (asEdge (h.one x) i) T u.Tbar u.A ((Q₀ x).N^c)) :=
  ((Gauge.fixed (h.numbers.pow_const _)).le
    ((Gauge.fixed (h.start_scale (fixed_pair h.one i))).mul
      (h.physical (fixed_pair h.one i)))).either (h.adjacent i c)

end Survey
end
end CoulombR12.Monitor
