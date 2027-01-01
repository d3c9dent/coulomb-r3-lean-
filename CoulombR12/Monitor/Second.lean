import CoulombR12.Monitor.Maxima

/-! Secondary height. Retract the square to the closed time triangle,
including its degenerate first date, then branch on t ≥ ℓ. -/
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

namespace Survey
variable (h : Survey F u Q₀)
include h


theorem second_read (v : Fixed e₀) (p : 0 < ℓ) (m : Measurable t₀)
    (k : ∀ x, t₀ x ∈ Icc ℓ T) :
    Measurable fun x => again (e₀ x) ℓ (t₀ x) := by
  let a (x : Free n) (z : ℝ × ℝ) := pushA ℓ (t₀ x) (max 0 z.1)
  let b (x : Free n) (z : ℝ × ℝ) := pushB ℓ (t₀ x) (max 0 z.1) (max 0 z.2)
  let f (x : Free n) := height (Q₀ x).N (e₀ x).initialScale (Repeat.radius (e₀ x))
  have u (x : Free n) (z : ℝ × ℝ) : a x z ∈ Icc 0 (t₀ x) ∧ b x z ∈ Icc 0 (t₀ x) ∧
      ℓ ≤ |a x z - b x z| := in_triangle p (k x).1 (le_max_left ..) (le_max_left ..)
  have w (x : Free n) : Icc 0 (t₀ x) ⊆ Icc 0 T := Icc_subset_Icc_right (k x).2
  have c : Gauge T f := h.height_read v
  have f₀ (x : Free n) := (trace (h.setup x).h0 (e₀ x)).crop
    (h.mem x (show t₀ x ∈ Icc 0 T from ⟨p.le.trans (k x).1,(k x).2⟩))
  apply maximum_read (g:=fun x z => min (f x (a x z)) (f x (b x z)))
  · intro x
    exact ((c.time x).comp_continuous (f:=a x) (by unfold a pushA; fun_prop)
      (fun z => w x (u x z).1)).min
        ((c.time x).comp_continuous (f:=b x) (by unfold b pushB pushA; fun_prop)
          (fun z => w x (u x z).2.1))
  · intro z
    exact (c.read (fun x => a x z) (by unfold a pushA; fun_prop) (fun x => w x (u x z).1)).min
      (c.read (fun x => b x z) (by unfold b pushB pushA; fun_prop) (fun x => w x (u x z).2.1))
  · intro x
    have z := u x (0,0)
    have g : 0 < again (e₀ x) ℓ (t₀ x) :=
      (lt_min ((f₀ x).hpos z.1) ((f₀ x).hpos z.2.1)).trans_le ((f₀ x).pair z.1 z.2.1 z.2.2)
    obtain ⟨i,pi,j,pj,d,r⟩ := (f₀ x).ordered_pair g
    refine ⟨(i,j),?_⟩
    simp only [a,b,max_eq_right pi.1,max_eq_right pj.1,(retraction pj.2 d).1,(retraction pj.2 d).2]
    exact r
  exact fun x z => (f₀ x).pair (u x z).1 (u x z).2.1 (u x z).2.2

lemma delayed (v : Fixed e₀) (p : 0 < ℓ) (b : ℓ ≤ T) :
    Gauge T (fun x t => again (e₀ x) ℓ (max ℓ t)) := by
  constructor
  · intro x
    refine (again_cont (h.setup x).h0 p (e₀ x)).comp
      (continuousOn_const.sup continuousOn_id) ?_
    exact fun _ z => ⟨le_max_left ..,(max_le b z.2).trans_eq (h.orbit x).finish.symm⟩
  exact fun t m k => h.second_read v p (measurable_const.max m)
    (fun x => ⟨le_max_left ..,max_le b (k x).2⟩)

end Survey
end
end CoulombR12.Monitor
