import CoulombR12.Restore.Band
import CoulombR12.Restore.Subtract

/-! Two compatible recorded histories, with exterior initial phases left entirely free. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

def active (B : VlasovBackground) (A : Graph.Settings) (cal : Calibration B)
    (w : Coordinates.Range) (P : GroupSystem n) :=
  {e : LocalEdge P | Marks.marked B A.ψ e ∨ e ∈ Marks.matching cal P w.p}

/-- The synchronized paths in a two-history estimate need a common
date only on edges of the retained region. -/
def onRegion (S : Set (Sym2 (Fin n))) (V : Set H.verts) :=
  {e ∈ S | ∃ x ∈ V, ∃ y ∈ V, s(x.val,y.val) = e}

lemma local_sheet {S : Set (Sym2 (Fin n))} {V : Set H.verts} {t' : Pins.Times n}
    (a : Moments.Sheet B A w r k d M K H hn hc S t')
    (same : ∀ x ∈ V, ∀ y ∈ V, H.Adj x y → t s(x.val,y.val) = t' s(x.val,y.val)) :
    Moments.Sheet B A w r k d M K H hn hc (onRegion S V) t := by
  constructor
  · rintro _ m ⟨u,x,i,y,j,rfl⟩ off
    rw [same x i y j m]
    exact a.eligible _ m u off
  rintro _ m loop ⟨u,x,i,y,j,rfl⟩ off
  rw [same x i y j m]
  exact a.path _ m loop u off

structure Duo (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (M K d D Z η : ℝ) (k b : ℕ) (c : Scene H) (T : Twin P Q) (V : Set H.verts) : Prop where
  cur : Curvature B
  actual : Actual B P
  actual' : Actual B Q
  dp : 0 < D
  large : Scales.maximum w ≤ η
  small : w.γ < η
  legal : c.Legal w
  tracks : Pins.Tracks H B.T c.t (w.variation Z k b)
  times : ∀ x ∈ V, ∀ y ∈ V, H.Adj x y → c.t s(x.val,y.val) ≤ duration P Q
  anchor : ∀ x ∈ V, ∀ y ∈ V, c.R.Adj x y → c.L.anchor x ≤ duration P Q
  size : ((edges H.coe).card:ℝ) ≤ Restoration.width D n
  pair_budget : (edges c.R).card ≤ w.g
  inp : Insertion.Inputs T w cal A Λ k c.slot M K d H (onRegion c.req.sync V) c.t
  acc : Ledger c.L c.R c.π (Ordering.price w B A k c.slot H c.forest T.size T.l.one)
  acc' : Ledger c.L c.R c.π (Ordering.price w B A k c.slot H c.forest T.size T.r.one)
  main : ∀ e ∈ c.forest.edgeSet, e ∉ c.R.edgeSet →
    (Moments.matched B A (Scales.params w c.slot) (edge H T.size T.l.one e) ↔ e ∈ c.strong)
  off : ∀ x ∈ V, ∀ y ∈ V, c.forest.Adj x y → ¬c.R.Adj x y →
    Moments.ForestDate B A w c.slot d M (edge H T.size T.l.one s(x,y)) (c.t (embedEdge H s(x,y))) ∧
    Moments.ForestDate B A w c.slot d M (edge H T.size T.r.one s(x,y)) (c.t (embedEdge H s(x,y))) ∧
    (Moments.matched B A (Scales.params w c.slot) (edge H T.size T.l.one s(x,y)) ↔
      Moments.matched B A (Scales.params w c.slot) (edge H T.size T.r.one s(x,y)))
  pairs : ∀ x y, c.R.Adj x y → Response.eligible T B A w c.slot s(x.val,y.val)
  disjoint : IsMatching LocalEdge.Adj (active B A cal w P)
  tol : A.ε = cal.tol
  middle : ∃ o, Insertion.Chosen B A w H c.π T.size T.l.one o ∧
    Insertion.Chosen B A w H c.π T.size T.r.one o
  extra : Extra w cal A n
  left : Ready w B A.A η P
  right : Ready w B A.A η Q
  outer : ∀ x : H.verts, untouched w B A.A η P x.val (row H x.val)
  outer' : ∀ x : H.verts, untouched w B A.A η Q x.val (row H x.val)

lemma physical_price (p : Dates.Ready cal A w.p Λ d M P) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) {i j : Fin n} (ne : i ≠ j) :
    bulkWeight P B.T A.A i j ≤ Graph.total B A (labels hn hc s(i,j)) P.t₁ := by
  let e := labels hn hc s(i,j)
  have eq : Marks.weight e B.T A.Tbar A.A = bulkWeight P B.T A.A e.left e.right :=
    P.pulseWeightMeasure_real_univ _ _ p.setup.h0 e.property.2
      (Repeat.regular e p.setup.h0 le_rfl).pos B.hT A.tp A.ap p.setup.n₃ p.stop
  refine le_trans ?_ (p.setup.physical p.test e)
  rw [eq]
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using ne)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,bulkWeight_symm P B.T A.A i j]

lemma outside (p : Dates.Ready cal A w.p Λ d M P) (l : Insertion.EdgeBounds w B A ε H hn hc)
    (sm : 2*ε ≤ η) (x : H.verts) : untouched w B A.A η P x.val (row H x.val) := by
  intro j ne h
  have rm : ¬H.Adj x.val j := fun m => h (in_row.mpr m)
  have z := l.touching s(x.val,j) ⟨rm,x.val,j,rfl,x.property,ne⟩
  exact (physical_price p hn hc ne).trans (z.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ n by omega)) sm))

end
end CoulombR12.Restore
