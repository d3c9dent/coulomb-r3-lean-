import CoulombR12.Moments.Slide

/-! Compatibility of the retained intervals follows from a median displacement estimate. A synchronized cycle uses only ordinary edge times. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Moments
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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
variable (w : Lane cal u r Λ d M l P)
    (w' : Lane cal u r Λ d M l Q)
open CoulombR3.Section3.PinMoment (growth delay perPin perPin_nn edge
  left right synchronized loop_in beside pathIntegral)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
variable {Δ v₁ : ℝ} {i₀ : LocalEdge P}
    {C : Finset (Sym2 H.verts)} {j₁ i₁ : Sym2 H.verts}
def Compatible (B : VlasovBackground) (u : Settings) (r : Coordinates.Range) (K : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (k : ℕ) (J : Pins.Request n) :=
  ∀ j ∈ H.edgeSet, j ∈ J.prescribed → governed B u r.p f H k J j →
    ∀ x ∈ J.target j, Flexible B u K (f j) x

structure Sheet (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (l k : ℕ) (d M K : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (S : Set (Sym2 (Fin n))) (τ : Pins.Times n) : Prop where
  eligible : ∀ j ∈ H.edgeSet, j ∈ S → ¬marked B u.ψ (labels hn hc j) →
    Allowed B u r l d M (labels hn hc j) (τ j)
  path : ∀ j ∈ H.edgeSet, j ∈ Pins.loopSupport H k → j ∈ S → ¬marked B u.ψ (labels hn hc j) →
    weak B u r.p (labels hn hc j) → Flexible B u K (labels hn hc j) (τ j)

include w in
theorem sheet (kp : 1 ≤ K) (eq : J.slot = l)
    (req : Valid B u r (labels hn hc) H b₀ J)
    (compat : Compatible B u r K (labels hn hc) H k J)
    (atTime : τ ∈ admitted B u r (labels hn hc) H k b₀ d M Z J hn) :
    Sheet B u r l k d M K H hn hc J.sync τ := by
  refine ⟨fun j m _ off => w.by_choice eq req atTime m (fun v => off v.1),?_⟩
  intro j m loop sy off weak
  have g : governed B u r.p (labels hn hc) H k J j := ⟨sy,loop,weak⟩
  by_cases pre : j ∈ J.prescribed
  · exact compat j m pre g _ (target_time req atTime m pre)
  exact flexible w kp (interquartile atTime m off g (fun p => False.elim (pre p)))

variable {S : Set (Sym2 (Fin n))}
include w in
theorem single (ch : Chord B u a H hn hc C j₁)
    (lim : Limits (Scales.params r l) cal u k K d a P.N)
    (time : Sheet B u r l k d M K H hn hc S τ)
    (cnt : C.card ≤ k) (sync : synchronized H S C j₁)
    (m : i₁ ∈ C) (ne : i₁ ≠ j₁) :
    moment (edge H hn hc j₁) (Icc 0 P.t₁) (pin (τ (embedEdge H i₁))) ≤
      perPin (Scales.params r l) K u.A d a P.N := by
  have lag := lag w ch lim m ne
  have h : embedEdge H i₁ ∈ Pins.loopSupport H k :=
    Finset.mem_image.mpr ⟨i₁,PinMoment.mem_short ch.loop cnt m,rfl⟩
  exact lag.bill w lim (time.eligible _ (ch.inside m) (sync _ m ne) (ch.off w lim m))
    (time.path _ (ch.inside m) h (sync _ m ne) (ch.off w lim m)) (ch.not_angular w lim)

end
end CoulombR12.Moments
