import CoulombR12.Fan.Twin
import CoulombR12.Fan.Ordered

/-! Borel events on an ordered list of internal labels. Forecast marks are retained only on internal links. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

def leaf (B : IntervalBackground) (J : Set PhasePoint) (s N : ℝ) (X : ℝ → PhasePoint) :=
  J ∩ ordinary B s N X

def link (F : FlowData a T) (J : Set PhasePoint) (s ψ : ℝ) (n : ℕ) :=
  {w : PhasePoint × PhasePoint | w.2 ∈ J ∧ supported F.extended w.2 ∧
    (w.1 ∈ leaf F.extended J s n (free F.extended w.2) ∨ w.1 ∈ marked F ψ J n w.2)}

lemma support_meas (B : IntervalBackground) : MeasurableSet {z | supported B z} :=
  measurableSet_le (measurable_fst.norm.add measurable_snd.norm) measurable_const

lemma leaf_meas (j : MeasurableSet J) (hs : s ∈ Icc 0 B.T)
    (h : Track s b R X) (N : ℝ) : MeasurableSet (leaf B J s N X) :=
  j.inter ((support_meas B).inter (hit_meas (f:=fun _ => X) (g:=free B) hs.1
    (fun _ => measurable_const) (free_meas B) (fun _ => h.cont) (free_cont hs.2)))

lemma link_meas (F : FlowData a T) (j : MeasurableSet J) (hs : s ∈ Icc 0 T) (ψ : ℝ) (n : ℕ) :
    MeasurableSet (link F J s ψ n) := by
  let B := F.extended
  have c : ∀ z, ContinuousOn (free B z) (Icc 0 s) := free_cont (B:=B) hs.2
  have h : MeasurableSet {w : PhasePoint × PhasePoint |
      hits s (scale n) (free B w.2) (free B w.1)} := hit_meas
    (f:=fun w : PhasePoint × PhasePoint => free B w.2) (g:=fun w => free B w.1) hs.1
    (fun t => (free_meas B t).comp measurable_snd) (fun t => (free_meas B t).comp measurable_fst)
    (fun w => c w.2) (fun w => c w.1)
  exact (measurable_snd j).inter ((measurable_snd (support_meas B)).inter
    (((measurable_fst j).inter ((measurable_fst (support_meas B)).inter h)).union
      (Initial.ticket_meas F n ψ j)))

structure Input (F : FlowData a T) (J : Set PhasePoint) (R d ψ : ℝ) (n : ℕ) : Prop
    extends Budget F R d n where
  meas : MeasurableSet J
  mark : ∀ z, (Initial.law F.extended).real (marked F ψ J n z) ≤ smallCost n

structure Endpoints (F : FlowData a T) (J : Set PhasePoint) (s R d : ℝ) (n : ℕ)
    (X Z : ℝ → PhasePoint) : Prop where
  time : s ∈ Icc 0 T
  left : Track s (scale n) R X
  right : Track s (scale n) R Z
  to_right : Launch F J s (radius n) R d (LaunchTest.tolerance n) X Z
  to_free : ∀ z ∈ J, Launch F J s (radius n) R d (LaunchTest.tolerance n) X (free F.extended z)

namespace Input
variable (g : Input F J R d ψ n)
include g

theorem fee (hs : s ≤ T) (hx : Track s (scale n) R X) :
    (Initial.law F.extended).real (leaf F.extended J s n X) ≤ largeCost n := by
  refine (measureReal_mono inter_subset_right).trans
    ((ordinary_price g.toPrices g.bound hs hx).trans ?_)
  linarith [large_pos g.pos]

theorem links (e : Endpoints F J s R d n X Z) :
    Links (Initial.law F.extended) (link F J s ψ n) (leaf F.extended J s n Z) (largeCost n) := by
  have i : s ∈ Icc 0 F.extended.T := e.time
  refine ⟨link_meas F g.meas e.time ψ n,leaf_meas g.meas i e.right _,?_,
    g.fee e.time.2 e.right,(large_pos g.pos).le⟩
  intro z
  by_cases u : supported F.extended z
  · have q := movable i (scale_pos g.pos) g.bound u
    have a := ordinary_price g.toPrices g.bound i.2 q
    have b := (g.mark z).trans g.ticket
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      ((add_le_add a b).trans_eq (by ring)))
    rintro y ⟨_,_,p|p⟩
    · exact Or.inl p.2
    · exact Or.inr p
  · rw [show {y | (y,z) ∈ link F J s ψ n} = ∅ from
      eq_empty_of_forall_notMem fun _ a => u a.2.1,measureReal_empty]
    exact (large_pos g.pos).le

end Input

end
end CoulombR12.Fan
