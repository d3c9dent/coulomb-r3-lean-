import CoulombR12.Insertion.Charges

/-! One step of the reverse insertion order with a single determinant loss and response bound. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Insertion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
variable {n k i j r z : ℕ} {N X Y d₀ δ M K ε η α β σ g h b a v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
    {D : Path (duration P Q) (Op (State n))} {L : Layout H.verts}
    {F R : SimpleGraph H.verts} {d : H.verts → ℕ} {e : Sym2 H.verts}
    {E J Z : Finset (Sym2 H.verts)} {l : List (Replay.Move H.verts)}
    {π : Plan H.verts} {W : CoordPowers z}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

variable (u : Inputs T w cal A Λ k r M K d₀ H S t)

variable {s : Replay.Move H.verts}
include u in
theorem insert_step (hi : i < w.J)
    (wire : Wires T B A H F R L t) (o : L.Rooted R d) (fit : L.Fits (duration P Q))
    (budget : Slot A.A (Scales.lo w r i) (Scales.hi w r i) w.σ g n δ)
    (lft : Check L R (Ordering.price w B A k r H F T.size T.l.one) i Z s)
    (rgt : Check L R (Ordering.price w B A k r H F T.size T.r.one) i Z s)
    (cl : ∀ e r, s = Replay.Move.ordinary e r → Agree L r)
    (time : ∀ X, s = Replay.Move.group X → ∀ e ∈ X, ∀ E, loopSet H.coe E → e ∈ E →
      spine F E e → synchronized H S E e)
    (cnt : (s.edges.card:ℝ) ≤ g) (mem : s.edges ⊆ edges H.coe)
    (dz : Disjoint (edges R) Z) (dis : Disjoint s.edges (edges R ∪ Z))
    (old : Ordered T H.verts L (edges R ∪ Z) (start (Scales.lo w r i) n) X) :
    Ordered T H.verts L (s.edges ∪ (edges R ∪ Z)) (finish (Scales.hi w r i) n) (δ+X) := by
  cases s with
  | weak e =>
    have h := embedded (mem (show e ∈ (Replay.Move.weak e).edges from Finset.mem_singleton_self _))
    exact one (e:=e) old fit dis budget.low (fun _ _ _ _ y =>
      u.weak_bill (a:=Scales.lo w r i) h y lft rgt)
  | ordinary e r₀ =>
    have h := embedded (mem (show e ∈ (Replay.Move.ordinary e r₀).edges from Finset.mem_singleton_self _))
    have c : Twin.Calm L T.ha (T.base (edges R ∪ Z)) e :=
      fun _ _ q => (lft.2 (cl _ _ rfl)).silent o fit dz old.reg q
    apply one (e:=e) old fit dis budget.ord
    intro v hv ok y z
    exact ordinary u h (Pruning.upper w r i).2 lft.1 rgt.1 c (T.base_dynamic _) old.1 fit old.reg
      (by rw [abs_of_nonneg hv.1]; exact hv.2) ok z
  | group E =>
    apply place (E:=E) old fit dis (budget.sync (E.card:ℝ) (by positivity) cnt)
    intro v _ ok y z
    exact group_bill u hi wire (time _ rfl) lft rgt fit ok ((T.base_dynamic _).stage _ _) z

end
end CoulombR12.Insertion
