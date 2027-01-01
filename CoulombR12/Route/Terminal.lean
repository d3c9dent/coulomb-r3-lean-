import CoulombR12.Route.Jump

/-! A terminal ordinary edge with free child. Every admitted witness yields either a snapshot on the same prefix or an integrated launch test. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

variable {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)] {c' : Sym2 V} {H : SimpleGraph V}

namespace Frame
variable (d : Frame V a T)

open Probe
attribute [local irreducible] Density.move Force.go
variable {G : Gate P} {s₀ : ℝ} {H₀ : Force T} {Z : ℝ → R3} {X : ℝ → PhasePoint}
    {π : RoughPin → Force T}
variable {c₀ : Sym2 V}


def seen (G : Gate P) (X : ℝ → PhasePoint) (Z : ℝ → R3) (D N : ℝ) (e : RoughPin) :=
  Fork.launch e ∈ G.admitted X e.2.1 Z D (roughDelta N ^ 3) (N^Jump.freeExp)

def snapshot (P : Density T) (v y : V) (p : V → RoughPin) (N t : ℝ) :=
  dist (d.position P p v t) (d.position P p y t) ≤ N^Jump.snapExp

theorem short_time (z : d.B = Window.canonical P) (l : d.edge v i) (u : Jump.Scale P C D N)
    (b : d.Trail G c₀ p i y C D R N s) (hi : d.free c₀ i) (hy : y ∈ d.inside c₀)
    (j : (p i).1 ∈ Icc 0 T) (ht : t ∈ Icc 0 s)
    (m : dist (d.position P p i t) (d.position P p y t) ≤ Jump.width C N)
    (w : |t-(p i).1| ≤ roughDelta N^3) :
    d.snapshot P v y p N (p i).1 := by
  have r := u.rates
  have h := Icc_subset_Icc le_rfl b.interval.2 ht
  have a := d.path_speed z (b.speed _ hi.1)
  have c := d.path_speed z (b.speed _ hy)
  have k : dist (d.position P p v (p i).1) (d.position P p i (p i).1) ≤ Jump.width C N := by
    unfold position
    rw [d.walk z l p j j,Force.go_self _ _ j]
    unfold Probe.origin Fork.base
    rw [Prod.fst_add,add_zero,_root_.dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact (b.pin i hi).2.2.1
  have e := (_root_.dist_comm _ _).trans_le ((dist_eq_norm _ _).trans_le
    ((a t h _ j).trans (mul_le_mul_of_nonneg_left w r.dn)))
  have f := (dist_eq_norm _ _).trans_le ((c t h _ j).trans (mul_le_mul_of_nonneg_left w r.dn))
  have step {x y z : R3} {a b : ℝ} (j : dist x y ≤ a) (k : dist y z ≤ b) :
      dist x z ≤ a+b := (dist_triangle ..).trans (add_le_add j k)
  have nn := Jump.entry_nn P d.reg.origin.2 r.cn r.hpos.le
  exact (step (step (step k e) m) f).trans (by linarith only [nn,r.snap])

theorem terminal (z : d.B = Window.canonical P) (l : d.edge v i) (u : Jump.Scale P C D N)
    (b : d.Trail G c₀ p i y C D R N s) (hi : d.free c₀ i) (hy : y ∈ d.inside c₀)
    (j : (p i).1 ∈ Icc 0 T) (f : d.g.force i = 0)
    (miss : ¬ d.snapshot P v y p N (p i).1) :
    seen G (d.path P p v) (d.position P p y) D N (p i) := by
  obtain ⟨t,ht,k⟩ := b.hit
  have gap : roughDelta N ^ 3 ≤ |t-(p i).1| :=
    le_of_not_gt fun h => miss (d.short_time z l u b hi hy j ht k h.le)
  refine ⟨s,b.launch _ (d.inside_parent l hi) _ hy _ (b.pin _ hi).2.2.1,
    d.child_time b hi j.1,d.start_speed z l j (b.speed _ hi.1),?_,t,ht,gap,?_⟩
  · have a₀ := d.lift (p:=p) (q:=p) z l f j (left_mem_Icc.mpr d.reg.origin.2) rfl
    rw [d.origin] at a₀
    change Fork.child P (d.path P p v) (p i).2.1 (Fork.launch (p i)) 0 ∈ G.inner
    rw [←a₀]
    exact b.initial _ hi.1 (mem_closedBall_self
      (Real.rpow_nonneg (zero_le_one.trans u.one.le) _))
  have h := Icc_subset_Icc le_rfl b.interval.2 ht
  unfold position at k
  rw [d.path_eq z _ _ h,d.lift (q:=p) z l f j h rfl] at k
  have r := u.rates
  have nn : 0 ≤ Jump.dropped P C (Jump.duration N) (Jump.width C N) (roughDelta N) :=
    add_nonneg (Jump.error_nn P d.reg.origin.2 r.cn r.hpos.le r.pn)
      (mul_nonneg (growth_pos P).le (by positivity))
  exact k.trans ((le_add_of_nonneg_left nn).trans r.free)

end Frame

end
end CoulombR12.Route
