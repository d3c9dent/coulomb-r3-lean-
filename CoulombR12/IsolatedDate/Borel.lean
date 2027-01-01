import CoulombR12.IsolatedDate.Wide

/-! The envelope is jointly Borel even as the propagated radius varies with the time differences. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

open FirstEquality (Known)
open OccupiedCycle (separated)
variable {X : Type} [MeasurableSpace X] {l : X → ℝ} {w : X → Dates × Twin}

lemma sep_m {e : X → Dates} (me : Measurable e) (ml : Measurable l) :
    Known fun x => e x ∈ separated a T d M r Q (l x+A) (q+A) := by
  have h : Known fun x => e x ∈ CycleLong.dates a T :=
    me (measurableSet_Icc.prod measurableSet_Icc)
  exact h.both ((Known.le measurable_const (me.snd.sub me.fst).abs).both
    (((Known.lt me.fst measurable_const).imp
      (Known.le (me.fst.abs.mul_const _) measurable_const)).both
    ((Known.lt me.snd measurable_const).imp
      (Known.le (me.snd.abs.mul_const _) ((ml.add_const _).const_mul _)))))

lemma hits_m (F : FlowData a T) (mk : MeasurableSet K) (mw : Measurable w)
    (ml : Measurable l) :
    Known fun x => w x ∈ hits F K M d r Q (l x) q A := by
  have kv : Known fun x => (w x).2 ∈ K ×ˢ K := mw.snd (mk.prod mk)
  have g : Known fun x => (launch F (w x).1.1 (w x).2).1 ∈ box (M*r) (M*Q) :=
    ((launch_m F).comp (mw.fst.fst.prodMk mw.snd)).fst box_m
  have f := ((launch_m F).comp (mw.fst.snd.prodMk mw.snd)).fst
  exact (sep_m mw.fst ml).both (kv.both (g.both
    (((Known.le f.fst.norm ((ml.add_const _).const_mul _)).both
      (Known.le f.snd.norm measurable_const)).congr fun _ => box_mem.symm)))

lemma ticket_vary (F : FlowData a T) (mk : MeasurableSet K) (mw : Measurable w)
    (ml : Measurable l) (M d r Q q A H : ℝ) :
    Measurable fun x => ticket F K M d r Q (l x) q A H (w x) := by
  have f : Measurable (fun x => ENNReal.ofReal ((r^3*Q)⁻¹*(H/l x^3))) :=
    ((measurable_const.div (ml.pow_const (3:ℕ))).const_mul _).ennreal_ofReal
  convert (f.indicator (hits_m (M:=M) (d:=d) (r:=r) (Q:=Q) (q:=q) (A:=A)
    F mk mw ml)) using 1
  funext x
  by_cases h : w x ∈ hits F K M d r Q (l x) q A <;> simp [ticket,h]

lemma ticket_m (F : FlowData a T) (mk : MeasurableSet K) (M d r Q L q A H : ℝ) :
    Measurable (ticket F K M d r Q L q A H) :=
  ticket_vary F mk measurable_id measurable_const ..

end
end CoulombR12.IsolatedDate
