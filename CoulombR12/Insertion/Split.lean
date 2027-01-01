import CoulombR12.Insertion.Forest

/-! Final simultaneous insertion for R12. Adapted from ATG CoordinatesSplit. -/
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

variable (np : Nonpair T w B A r d₀ M H L t J) (fit : L.Fits (duration P Q))
include u np fit

theorem nonpair_bill (a1 : duration P Q ≤ 1) (hr : |v| ≤ 1) (dis : Disjoint S₀ J)
    (sub : J ⊆ U₀) (reg : (L.matrix T.ha (lastStage T S₀ U₀ v)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S₀ U₀ v) Y) (b0 : 0 ≤ ρ)
    (cb : L.Cost T.ha (lastStage T S₀ U₀ v) (T.feedback H.verts) 0 ρ Y)
    {N : ℝ} (hN : (J.card:ℝ) ≤ N) :
    L.Cost T.ha (lastStage T S₀ U₀ v) (T.pile J) (flat (constant cal M))
      (N * (nearFee (Scales.params w r) (constant cal M) ρ n + thin (Scales.params w r) n)) Y := by
  let test := fun e => Moments.matched B A (Scales.params w r) (edge H T.size T.l.one e)
  let I := J.filter test
  let O := J.filter fun e => ¬ test e
  have a := Finset.filter_subset test J
  have o := Finset.filter_subset (fun e => ¬ test e) J
  have z := match_exclusive u.first T.size T.l.one (a.trans np.mem)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hm' := constant_nn cal u.first.data.paid.fixed
  have ds : 0 ≤ D₀ (Scales.params w r) n := by unfold D₀; positivity
  have w := matching_bill (M:=I) a1 hr (Disjoint.mono_right a dis) (a.trans sub) fit reg y cb
    hm' ds b0 z (p:=(Scales.params w r)) (β:=(n:ℝ)^(-(Scales.params w r).nu))
    (fun i j h => nonpair_on u np i j (a h) (Finset.mem_filter.mp h).2)
  have v := nonpair_off u np fit reg (last_dynamic T S₀ U₀ v) y o
    (fun _ h => (Finset.mem_filter.mp h).2)
  have eq : I ∪ O = J := Finset.filter_union_filter_not_eq ..
  have dd : Disjoint I O := Finset.disjoint_left.mpr
    (fun _ i e => (Finset.mem_filter.mp e).2 (Finset.mem_filter.mp i).2)
  rw [← eq,T.pile_union _ _ dd]
  refine (w.add v).mono (add_zero _).le ?_ y.1
  have ci : (I.card:ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card a)).trans hN
  have co : (O.card:ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card o)).trans hN
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ci (mul_nonneg (by norm_num) (tariff_nn hm' ds b0 (by positivity))))
    (mul_le_mul_of_nonneg_right co (by unfold thin; positivity))

end
end CoulombR12.Insertion
