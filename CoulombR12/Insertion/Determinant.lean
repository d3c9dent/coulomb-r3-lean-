import CoulombR12.Insertion.Response
import CoulombR12.Insertion.Final

/-! Both histories use the same ledger. The reference bound and exterior row estimate are kept explicit until supplied by the propagation argument. -/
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

variable {O U₀ S₀ : Finset (Sym2 H.verts)} {ρ : ℝ} {R' : Exterior.Rules (Fin n)}

variable {o : Bool} {c : ℝ}

theorem det_bound
    (lad : Ladder T w cal A Λ k r M K d₀ H S t L R (π.tree H.coe) W g (toll z))
    (om : Omitted H R π g z) (conv : Convention L (π.tree H.coe) π S)
    (lft : Ledger L R π (Ordering.price w B A k r H (π.tree H.coe) T.size T.l.one))
    (rgt : Ledger L R π (Ordering.price w B A k r H (π.tree H.coe) T.size T.r.one))
    (pc : Chosen B A w H π T.size T.l.one o) (qc : Chosen B A w H π T.size T.r.one o)
    (sub : R ≤ π.tree H.coe)
    (ref : L.Bound T.ha (T.ref R) (cap W π.count n))
    (np : Nonpair T w B A r d₀ M H L t (edges (π.tree H.coe) \ edges R))
    (fb : Control R' T (feed w.α w.σ n)) (rh : R'.H = H)
    (l : Sparse H A.A ε w.α T.size T.l.one) (q : Sparse H A.A ε w.α T.size T.r.one)
    (cnt : ((edges H.coe).card:ℝ) ≤ c*Real.log n)
    (ro : Room ((n:ℝ)^((Scales.params w r).chi/1000)) ((n:ℝ)^((Scales.params w r).chi/500))
      (flat (constant cal M))
      (lateFee (Scales.params w r) (constant cal M) w.α w.σ A.A ε c n) (toll z)) :
    L.Bound T.ha T.whole ((n:ℝ)^((Scales.params w r).chi/500)) ∧
      1/2 ≤ |(L.matrix T.ha T.whole).det| := by
  have mid := respbefore lad om conv lft rgt pc qc ref (toll_pos z)
  obtain ⟨ds,eq⟩ := Plan.partition om sub
  obtain ⟨_,f,d⟩ := install_final lad.estimates np lad.fit fb rh l q ds eq
    ((Nat.cast_le.mpr (Finset.card_le_card np.mem)).trans cnt) ro mid.1 mid.reg
  refine ⟨f,le_trans ?_ ((mul_le_mul_of_nonneg_left mid.2 (Real.exp_pos _).le).trans d)⟩
  rw [← Real.exp_add,← neg_add]
  exact half (J:=z) (by linarith)

end
end CoulombR12.Insertion
