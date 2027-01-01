import CoulombR12.Ordering.Assets

/-! Uniform estimates for every slot and every batch, using one clock constant for ordinary and prescribed times. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ordering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Extraction
open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section3.PinMoment (edge)
open Coordinates Coordinates.Replay Coordinates.Tree
open Coordinates.Range (Order forest_eq Mode Given Branch eight)
variable {n k i j m l : ℕ} {N T D Z d a t b₀ c₀ α β ψ ε η L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ}
    {F : FlowData a T} {x₀ : Section4.Marginal.Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}
    {J : H.coe.Subgraph} {c : Order H} {X : List (Sym2 H.verts)}
    {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

variable {m₀ : Mode H} {q : Branch H} {j₀ : Sym2 H.verts}
    {C : Finset (Sym2 H.verts)} {v₀ : Sym2 (Fin n)}
    {req : Pins.Request n} {τ : Pins.Times n}

def Bounds (w : Coordinates.Range) (cal : Calibration B) (A : Settings)
    (k : ℕ) (K d N : ℝ) :=
  ∀ i ≤ w.g, ∀ j < w.J, Moments.Limits (Scales.params w i) cal A k K d (Scales.lo w i j) N

theorem bounds (small : Scales.Tiny w ε) (sl : Dates.Slots w Λ d)
    (room : Scales.maximum w ≤ min A.κ (10*A.a)) (cal : Calibration B) (k : ℕ)
    (kp : 1 ≤ K) (kw : 2*Moments.spread cal A ≤ K) :
    ∀ᶠ n : ℕ in atTop, Bounds w cal A k K d n := by
  unfold Bounds
  apply (Filter.eventually_all_finite (Set.finite_Iic w.g)).mpr
  intro i hi
  apply (Filter.eventually_all_finite (Set.finite_Iio w.J)).mpr
  intro j hj
  obtain ⟨lo,hi'⟩ := Scales.stage small hi hj
  obtain ⟨ap,ab,_⟩ := Scales.bounds w i j
  have cap := (ab.le.trans (Scales.greatest w i j)).trans room
  exact Moments.limits cal A _ k kp kw ap (le_min_iff.mp cap)
    (by linarith only [lo,sl.sizes.d_lt (Nat.succ_le_succ hi),sl.sizes.1]) hi'

theorem automatic (small : Scales.Tiny w ε) (sl : Dates.Slots w Λ d)
    (room : Scales.maximum w ≤ min A.κ (10*A.a)) (cal : Calibration B) (k : ℕ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, Bounds w cal A k (Outer.constant cal A M) d n :=
  bounds small sl room cal k (Outer.bound cal A M).1 (Outer.bound cal A M).2.1

lemma room_nn (w : Coordinates.Range) (h : Scales.maximum w ≤ min A.κ (10*A.a)) :
    0 ≤ min A.κ (10*A.a) :=
  ((Scales.bounds w 0 0).1.trans (Scales.bounds w 0 0).2.1).le.trans h

end
end CoulombR12.Ordering
