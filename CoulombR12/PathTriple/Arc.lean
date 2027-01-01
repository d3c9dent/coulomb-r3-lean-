import CoulombR12.PathTriple.First

/-! With two very small consecutive gaps the last time is in a moving interval of length four times the short scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathTriple
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}

def dates (n : ℕ) (s : ℝ) := Icc (s-2*gap n) (s+2*gap n)

lemma dates_m (n : ℕ) (s : ℝ) : MeasurableSet (dates n s) := measurableSet_Icc

lemma dates_mem (l : |t-s| < gap n) (r : |v-t| < gap n) : v ∈ dates n s := by
  obtain ⟨d,e⟩ := abs_lt.mp l
  obtain ⟨f,g⟩ := abs_lt.mp r
  exact ⟨by linarith,by linarith⟩

variable (F : FlowData a T) (k : Bin n C) (w : PhasePoint)

def short (z : PhasePoint) (s v : ℝ) :=
  if v ∈ dates n s then edge F k z w v else 0

def arc (z : PhasePoint) (s : ℝ) :=
  ∫⁻ v in Icc (-a) T, short F k w z s v

lemma short_m {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → PhasePoint} {S V : Ω → ℝ}
    (z : Measurable Z) (s : Measurable S) (v : Measurable V) :
    Measurable fun u => short F k w (Z u) (S u) (V u) :=
  Measurable.ite ((measurableSet_le (s.sub measurable_const) v).inter
    (measurableSet_le v (s.add measurable_const))) (edge_m F k z measurable_const v) measurable_const

lemma arc_m : Measurable (uncurry (arc F k w)) :=
  (short_m F k w measurable_fst.fst measurable_fst.snd measurable_snd).lintegral_prod_right'

lemma arc_ne (z : PhasePoint) (s : ℝ) : arc F k w z s ≠ ∞ := by
  have h : arc F k w z s ≤ W F C k.p k.q z w := by
    apply lintegral_mono
    intro v
    unfold short
    split
    · exact le_rfl
    exact bot_le
  exact (h.trans_lt (lt_top_iff_ne_top.mpr (finite F k z w))).ne

lemma arc_price (cn : 0 ≤ C) (s : ℝ) :
    (∫⁻ z, arc F k w z s) ≤
      ENNReal.ofReal (PairIntegral.unit C*(4*gap n)) := by
  have r : Measurable (uncurry fun z v => short F k w z s v) :=
    short_m F k w measurable_fst measurable_const measurable_snd
  have l (v : ℝ) (hv : v ∈ Icc (-a) T) :
      (∫⁻ z, short F k w z s v) ≤
        (dates n s).indicator (fun _ => ENNReal.ofReal (PairIntegral.unit C)) v := by
    by_cases e : v ∈ dates n s
    · simp only [short,ite_eq_left e,indicator_of_mem e]
      exact PairIntegral.fixed F k hv cn w
    simp only [short,ite_eq_right e,lintegral_zero]
    exact bot_le
  unfold arc
  rw [lintegral_lintegral_swap (f:=fun z v => short F k w z s v) r.aemeasurable]
  refine (setLIntegral_mono' measurableSet_Icc l).trans
    ((setLIntegral_le_lintegral _ _).trans_eq ?_)
  rw [lintegral_indicator (dates_m ..),setLIntegral_const,dates,Real.volume_Icc,
    ←ENNReal.ofReal_mul (PairIntegral.unit_nn C)]
  congr 1
  ring

end
end CoulombR12.PathTriple
