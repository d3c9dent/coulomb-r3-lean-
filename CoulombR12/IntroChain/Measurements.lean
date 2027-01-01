import CoulombR12.IntroChain.Blocks

/-! Recovering the three initial phases and preserving their joint volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntroChain
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {T s t : ℝ}

set_option synthInstance.maxSize 4096

lemma phase_sub (y : PhasePoint) : MeasurePreserving (fun x => x-y) volume volume := by
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_right volume (-y.1)).prod (measurePreserving_add_right volume (-y.2))

abbrev Three := (PhasePoint × PhasePoint) × PhasePoint

/-- Record Z₁(0), Z₂(s)−Z₁(s), Z₃(t)−Z₂(t). -/
def record (P : Density T) (s t : ℝ) (z : Three) : Three :=
  ((z.1.1,P.move 0 s z.1.2 - P.move 0 s z.1.1), P.move 0 t z.2 - P.move 0 t z.1.2)

def recover (P : Density T) (s t : ℝ) (w : Three) : Three :=
  let y := P.move s 0 (w.1.2 + P.move 0 s w.1.1)
  ((w.1.1,y),P.move t 0 (w.2 + P.move 0 t y))

variable (P : Density T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
include hs ht

theorem reconstruct : LeftInverse (recover P s t) (record P s t) ∧
    RightInverse (recover P s t) (record P s t) := by
  have a := left_mem_Icc.mpr (hs.1.trans hs.2)
  constructor
  · intro z
    simp only [recover,record,sub_add_cancel,P.inverse_move a hs _,P.inverse_move a ht _]
  intro w
  simp only [recover,record,P.inverse_move hs a _,P.inverse_move ht a _,add_sub_cancel_right]

/-- The two times can occur in any order, and may coincide. -/
theorem volume_preserved : MeasurePreserving (record P s t) volume volume := by
  have hz := left_mem_Icc.mpr (hs.1.trans hs.2)
  have a : MeasurePreserving (fun z : PhasePoint × PhasePoint =>
      (z.1,P.move 0 s z.2 - P.move 0 s z.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure PhasePoint)).skew_product
      (g:=fun x y => P.move 0 s y - P.move 0 s x)
      (((P.move_preserves hz hs).measurable.comp measurable_snd).sub
        ((P.move_preserves hz hs).measurable.comp measurable_fst))
      (Eventually.of_forall fun x =>
        ((phase_sub (P.move 0 s x)).comp (P.move_preserves hz hs)).map_eq)
  exact a.skew_product (g:=fun x y => P.move 0 t y - P.move 0 t x.2)
    (((P.move_preserves hz ht).measurable.comp measurable_snd).sub
      ((P.move_preserves hz ht).measurable.comp measurable_fst.snd))
    (Eventually.of_forall fun x =>
      ((phase_sub (P.move 0 t x.2)).comp (P.move_preserves hz ht)).map_eq)

end
end CoulombR12.IntroChain
