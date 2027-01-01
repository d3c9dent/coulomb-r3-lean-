import CoulombR12.Retiming.Row

/-! Conditionally on the raw time and all other rows, the change is a composition of two translations and the child flow. -/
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

include e in
lemma rigid (A : Schedule M) (p : V → RoughPin) (t : ℝ) (z : PhasePoint) :
    let q := update p y (t,z)
    let r := update p y (t,0)
    b.run (A.pins q) x = b.run (A.pins r) x := by
  intro q r
  apply run_eq
  apply roughArrayForest_ancestor
  · intro i h
    have a : i ≠ y := by
      rintro rfl
      have u := b.shallow h
      have v := b.increasing e
      omega
    have s : SameDates q r := by
      intro j
      by_cases eq : j = y
      · subst j; simp [q,r]
      simp [q,r,eq]
    rw [Schedule.pins,Schedule.pins,A.respect _ _ s]
    simp [q,r,a]
  exact fun _ _ => rfl

lemma translate (b : Frame V a T) (y : V) (s t : Icc (-a) T) (W W' : PhasePoint) :
    MeasurePreserving (fun z => point b y s t (W + z) - W') volume volume := by
  let : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  exact (measurePreserving_sub_right volume W').comp
    ((preserve b y s t).comp (measurePreserving_add_left volume W))

include d mem e in
lemma on_phase (A B : Schedule M) (p : V → RoughPin) (t : ℝ) :
    MeasurePreserving (fun z : PhasePoint =>
      (replacement U A B x y (update p y (t,z))).2) volume volume := by
  let r := update p y (t,(0:PhasePoint))
  let f := frame U r
  let a := A.date b r y
  let c := B.date b r y
  have h := translate f y a c (f.run (A.pins r) x a) (f.run (A.pins r) x c)
  convert h using 1
  funext z
  symm
  let q := update p y (t,z)
  have off : EqualOff M q r := by
    intro i l
    have ne : i ≠ y := fun m => l (m.symm ▸ mem)
    simp [q,r,ne]
  have eq : frame U q = f := congrArg b.change (d.indep off)
  have same : SameDates q r := by
    intro i
    by_cases w : i = y
    · subst i; simp [q,r]
    simp [q,r,w]
  have u : B.date b q y = c := by unfold c Schedule.date; rw [B.respect _ _ same]
  have v : tick f (A.pins q y).1 = a := by
    change tick f (A.time q y) = _
    rw [A.respect _ _ same]; rfl
  have w : (A.pins q y).2 = z := by change (q y).2 = _; simp [q]
  have j := rigid (b:=f) (x:=x) (y:=y) e A p t z
  change f.run (A.pins q) x = f.run (A.pins r) x at j
  change _ = row U A q y (B.date b q y) - row U A q x (B.date b q y)
  unfold row
  rw [eq,u,j]
  change _ = point f y (zero f) c (f.initial (A.pins q) y) - _
  rw [enter (b:=f) e,v,j,w,travel]

include d mem e in
lemma on_row (A B : Schedule M) (p : V → RoughPin) (ρ : Measure ℝ) [SigmaFinite ρ] :
    MeasurePreserving (fun z => replacement U A B x y (update p y z)) (ρ.prod volume)
      (ρ.prod volume) := by
  let g := fun t z => (replacement U A B x y (update p y (t,z))).2
  have m : Measurable (uncurry g) :=
    ((replacement_meas U A B x y).comp (measurable_update p)).snd
  have u := (MeasurePreserving.id ρ).skew_product (g:=g) m
    (Eventually.of_forall fun t => (on_phase d e mem A B p t).map_eq)
  convert u using 1
  funext z
  exact Prod.ext (by simp [replacement]) rfl

end
end CoulombR12.Retiming
