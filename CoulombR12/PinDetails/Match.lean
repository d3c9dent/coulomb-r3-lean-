import CoulombR12.Insertion.Forest

/-! The two configurations need only agree on the intersection with the nonpaired forest. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1

open Insertion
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

def allAngular (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (r : ℕ)
    (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Finset (Sym2 H.verts) :=
  (edges H.coe).filter fun e => Moments.matched B A (Scales.params w r) (edge H hn hc e)

theorem restriction (lane : Moments.Lane cal A w Λ d₀ M r P)
    (np : Nonpair T w B A r d₀ M H L t J) :
    let left := allAngular w B A r H T.size T.l.one
    let right := allAngular w B A r H T.size T.r.one
    J ∩ left = J ∩ right ∧ Exclusive left ∧ Exclusive (J ∩ left) ∧
    (∀ e ∈ J, e ∈ J ∩ left ↔
      Individual.Isolated B (edge H T.size T.l.one e) A.ε ∧
      (n:ℝ)^(-(Scales.params w r).chi) ≤ Angles.angle (edge H T.size T.l.one e)) := by
  intro left right
  have spec (e) (a : e ∈ J) : e ∈ J ∩ left ↔
      Moments.matched B A (Scales.params w r) (edge H T.size T.l.one e) := by
    simp [left,allAngular,a,np.mem a]
  refine ⟨?_,match_exclusive lane T.size T.l.one (Finset.filter_subset _ _)
    (fun _ z => (Finset.mem_filter.mp z).2),
    match_exclusive lane T.size T.l.one ((Finset.inter_subset_left).trans np.mem)
    (fun _ z => (spec _ (Finset.mem_inter.mp z).1).mp z),fun e a => by
      simpa only [Moments.matched,lane.data.size] using spec e a⟩
  ext e
  by_cases he : e ∈ J
  · exact (spec e he).trans ((np.same e he).trans (by simp [right,allAngular,he,np.mem he]))
  simp [he]

end
end CoulombR12.PinDetails
