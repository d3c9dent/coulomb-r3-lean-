import CoulombR12.Retiming.Schedule

/-! Change one clock and its phase translation. The raw sampling dates stay unchanged. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type u} [Fintype V] [DecidableEq V] {a T C N : ℝ}
    {b : Frame V a T} {U : Frame.Pulses b C N}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

def replacement (U : Frame.Pulses b C N) (A B : Schedule M) (x y : V)
    (p : V → RoughPin) : RoughPin :=
  ((p y).1,row U A p y (B.date b p y) - row U A p x (B.date b p y))

def change (U : Frame.Pulses b C N) (A B : Schedule M) (x y : V) (p : V → RoughPin) :=
  update p y (replacement U A B x y p)

lemma replacement_meas (U : Frame.Pulses b C N) (A B : Schedule M) (x y : V) :
    Measurable (replacement U A B x y) := by
  have h : Measurable (fun p => B.date b p y) :=
    continuous_projIcc.measurable.comp ((measurable_pi_apply y).comp B.borel)
  exact (measurable_pi_apply y).fst.prodMk ((row_meas U A y h).sub (row_meas U A x h))

lemma away (h : j ≠ y) : change U A B x y p j = p j := update_of_ne h _ _

lemma dates (U : Frame.Pulses b C N) (A B : Schedule M) (x y : V) (p : V → RoughPin) :
    SameDates p (change U A B x y p) := by
  intro j
  by_cases h : j = y
  · subst j; rw [change,update_self]; rfl
  rw [away h]

include mem in
lemma fixed : EqualOff M p (change U A B x y p) := by
  intro i h
  exact (away (show i ≠ y from fun w => h (w.symm ▸ mem))).symm

include agree in
lemma same_pin (h : j ≠ y) :
    B.pins (change U A B x y p) j = A.pins p j := by
  rw [Schedule.pins,←B.respect _ _ (dates U A B x y p),away h,←agree _ _ h]
  rfl

structure Equivalent (U : Frame.Pulses b C N) (A B : Schedule M) (p q : V → RoughPin) : Prop where
  fixed : EqualOff M p q
  dates : SameDates p q
  initial : ∀ i, (frame U q).initial (B.pins q) i = (frame U p).initial (A.pins p) i

variable (r : Equivalent U A B p q)

include r d in
lemma Equivalent.rows (i : V) : row U B q i = row U A p i := by
  have h := r.initial i
  have g : frame U q = frame U p := congrArg b.change (d.indep r.fixed).symm
  unfold row
  rw [g] at h ⊢
  exact run_eq _ h

include r in
lemma Equivalent.trans {w : V → RoughPin} (v : Equivalent U B D q w) : Equivalent U A D p w :=
  ⟨fun i h => (r.fixed i h).trans (v.fixed i h), fun i => (r.dates i).trans (v.dates i),
   fun i => (v.initial i).trans (r.initial i)⟩

end
end CoulombR12.Retiming
