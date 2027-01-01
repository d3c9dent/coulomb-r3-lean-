import CoulombR12.QuantileDetails.Low

/-! The permitted outer decile and the second central interval at a cycle occurrence. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.QuantileDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Outer
open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}
open Moments
variable (w : Lane cal u r Λ d M l P)
variable {C A' : Finset (Sym2 (Fin n))} {j₁ i₁ : Sym2 (Fin n)}
    {S : Set (Sym2 (Fin n))} {Δ : ℝ} {U V' : Set ℝ}

include w in
/-- Exact normalized mass, location relative to the physical median,
and the interquartile comparison at a retained outer interval. -/
theorem interval (plan : Outer.Span B u f C Δ j₁ i₁ U V')
    (off : ¬marked B u.ψ (f j₁)) (iso : Isolated B (f j₁) u.ε)
    (weight : P.N^(-(1/10:ℝ)) ≤ Dates.mass B u (f j₁))
    (keep : ¬Outer.remove cal u (f j₁)) :
    let e := f j₁
    (physical B u e).real U / Dates.mass B u e = 1/10 ∧
    V' ⊆ Dates.middle B u (f i₁) ∧
    (∀ x ∈ U, |x-median B u e| ≤ 2*Outer.radius cal u M*duration e) ∧
    (⨆ x ∈ U, |x-median B u e|) ≤ 2*Outer.radius cal u M*duration e ∧
    duration e ≤ 2*spread cal u * Real.log P.N^2 * diam (Dates.middle B u e) := by
  intro e
  have h := w.data.setup
  have pos : 0 < Dates.mass B u e := (h.omega B u e).pos
  have pr := (plan.probabilities h).1
  obtain ⟨sub,mid,_⟩ := plan.intervals h
  have band₀ := retained w off iso weight keep
  have centre₀ : |median B u e-centre e| ≤ Outer.radius cal u M*duration e :=
    band₀ (median_mem w.data e).2.2
  have num : ∀ x ∈ U, |x-median B u e| ≤ 2*Outer.radius cal u M*duration e := by
    intro x hx
    have a : |x-centre e| ≤ Outer.radius cal u M*duration e := band₀ (sub hx)
    linarith only [a,centre₀,abs_sub_le x (centre e) (median B u e),
      abs_sub_comm (centre e) (median B u e)]
  refine ⟨?_,mid,num,?_,?_⟩
  · rw [div_eq_iff pos.ne']
    exact pr.trans (by change Dates.mass B u e / 10 = _; ring)
  · have nn : 0 ≤ 2*Outer.radius cal u M*duration e := by linarith [abs_nonneg (median B u e-centre e)]
    apply ciSup_le
    intro x
    by_cases hx : x ∈ U
    · rw [ciSup_pos hx]
      exact num x hx
    rw [ciSup_neg hx,Real.sSup_empty]
    exact nn
  · rw [show diam (Dates.middle B u e) = quart B u e from
      Real.diam_Icc ((h.omega B u e).mono P.t₁ (by norm_num : (1:ℝ)/4 ≤ 3/4))]
    exact quart_width w iso

end
end CoulombR12.QuantileDetails
