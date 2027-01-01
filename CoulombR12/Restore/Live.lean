import CoulombR12.Restore.Duo

/-! The surviving angular interactions and joint pairs form one matching even at the selected smaller threshold. -/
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

variable {V : Set H.verts}
namespace Duo
variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

lemma fit : duration P Q ≤ B.T := (min_le_left ..).trans g.actual.stop
omit g in
lemma hn1 (_g : Duo w cal A Λ M K d D Z η k b c T V) : 1 < (n:ℝ) := by
  exact_mod_cast (show 1 < n by have := T.size; omega)
omit g in
lemma inc (_g : Duo w cal A Λ M K d D Z η k b c T V) : c.forest ≤ H.coe := deleteEdges_le _
lemma stamp (i : x ∈ V) (j : y ∈ V) (m : H.Adj x y) : pin (c.t s(x.val,y.val)) ∈ common P Q :=
  ⟨le_max_right ..,max_le (g.times x i y j m) T.ha⟩
lemma landing (i : x ∈ V) (j : y ∈ V) (a : H.Adj x y) : activeTime c x y ∈ common P Q := by
  unfold activeTime
  split
  next q => exact ⟨le_max_right ..,g.anchor _ i _ j q⟩
  exact g.stamp i j a

lemma local_edge (a : Live c x y) :
    edge H T.size T.l.one s(x,y) ∈ active B A cal w P := by
  by_cases q : c.R.Adj x y
  · exact Or.inl (g.pairs x y q).1.1
  obtain ⟨u,v⟩ := (g.main s(x,y) a.1 q).mpr (a.2.resolve_left q)
  rw [g.tol] at u
  have n₁ : 1 ≤ P.N := by rw [T.l.size]; exact g.hn1.le
  refine Or.inr ⟨u,(Real.rpow_le_rpow_of_exponent_le n₁ ?_).trans v⟩
  exact neg_le_neg (div_le_div_of_nonneg_right (Scales.at_most w c.slot) (by norm_num))

lemma unique (a : Live c x y) (b : Live c x z) : y = z := by
  by_contra ne
  have p := g.disjoint _ (g.local_edge a) _ (g.local_edge b)
  let f := edge H T.size T.l.one s(x,y)
  let g' := edge H T.size T.l.one s(x,z)
  have lf : s(f.left,f.right) = s(x.val,y.val) :=
    labels_spec T.size T.l.one s(x.val,y.val)
      (by simpa using (show H.Adj x y from g.inc a.1).ne)
  have lg : s(g'.left,g'.right) = s(x.val,z.val) :=
    labels_spec T.size T.l.one s(x.val,z.val)
      (by simpa using (show H.Adj x z from g.inc b.1).ne)
  apply p
  change f.Adj g'
  constructor
  · intro e
    rw [e,lg] at lf
    exact ne (Subtype.ext (by rcases Sym2.eq_iff.mp lf with q|q <;> grind))
  rcases Sym2.eq_iff.mp lf with q|q <;> rcases Sym2.eq_iff.mp lg with r|r <;> grind

lemma moment (i : x ∈ V) (j : y ∈ V) (a : c.forest.Adj x y) (np : ¬ c.R.Adj x y) :
    let s := pin (c.t s(x.val,y.val))
    let f := fun t => |t-s| * T.K s(x.val,y.val) t
    let p := Scales.params w c.slot
    let W := PinMoment.window p n (duration P Q) s
    (¬Live c x y → (∫ t in common P Q, f t) ≤ drag (band w c.slot) n) ∧
    (Live c x y → (∫ t in common P Q, f t) ≤ Insertion.constant cal M ∧
      (∫ t in common P Q \ W, f t) ≤ PinMoment.hν p n) := by
  obtain ⟨l,r,m⟩ := g.off x i y j a np
  have v := Moments.extended g.inp.first g.inp.second T.size T.l.one T.r.one s(x.val,y.val) l r m
  have b := g.main s(x,y) a np
  exact ⟨fun q => (v.1 (fun e => q ⟨a,Or.inr (b.mp e)⟩)).trans
    (Real.rpow_le_rpow_of_exponent_le g.hn1.le (by linarith only [(room w c.slot).1])),
    fun q => let h := v.2 (b.mpr (q.2.resolve_left np)); ⟨h.1,h.2.1⟩⟩

end Duo

end
end CoulombR12.Restore
