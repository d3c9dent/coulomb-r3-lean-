import CoulombR12.Fork.Law
import CoulombR3.Section2.RoughPinDisintegration

/-! Group ordinary pin variables as a pair of translations and a pair of time-velocity launches. The generic permutation follows ATG's RoughPinDisintegration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

variable {e : Launch × Launch} {U : Set (Launch × Launch)}


theorem permute {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (ma : Measure A) (mb : Measure B) (mx : Measure X) (my : Measure Y)
    [SFinite ma] [SFinite mb] [SFinite mx] [SFinite my] :
    MeasurePreserving (fun p : (A × X) × (B × Y) => ((p.1.2,p.2.2),(p.1.1,p.2.1)))
      ((ma.prod mx).prod (mb.prod my)) ((mx.prod my).prod (ma.prod mb)) := by
  have h₁ := measurePreserving_prodAssoc ma mx (mb.prod my)
  have h₂ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc mx mb my)
  have h₃ : MeasurePreserving (Prod.map Prod.swap id)
      ((mx.prod mb).prod my) ((mb.prod mx).prod my) :=
    (Measure.measurePreserving_swap (μ := mx) (ν := mb)).prod (MeasurePreserving.id my)
  have h₄ := measurePreserving_prodAssoc mb mx my
  have h₅ := (MeasurePreserving.id ma).prod (h₄.comp (h₃.comp h₂))
  have h₆ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ma mb (mx.prod my))
  exact (Measure.measurePreserving_swap (μ := ma.prod mb) (ν := mx.prod my)).comp
    (h₆.comp (h₅.comp h₁))


def ref (T R : ℝ) (m : Measure R3) : Measure RoughPin :=
  (times T).prod (m.prod (roughPinVelocityLaw R))

def pin (x : R3) (l : Launch) : RoughPin := (l.1,x,l.2)
def insertPair (z : PhasePoint × Launch × Launch) : RoughPin × RoughPin :=
  (pin z.1.1 z.2.1,pin z.1.2 z.2.2)

lemma insert_one (T : ℝ) (rp : 0 < R) (m : Measure R3) [SFinite m] :
    MeasurePreserving (fun z : R3 × Launch => pin z.1 z.2) (m.prod (law T R)) (ref T R m) := by
  have := velocity_finite rp
  have e := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc m (times T) (roughPinVelocityLaw R))
  exact (measurePreserving_prodAssoc (times T) m _).comp
    (((Measure.measurePreserving_swap (μ:=m) (ν:=times T)).prod
      (MeasurePreserving.id (roughPinVelocityLaw R))).comp e)

theorem insert_pair (T : ℝ) (rp : 0 < R) (m n : Measure R3) [SFinite m] [SFinite n] :
    MeasurePreserving insertPair ((m.prod n).prod ((law T R).prod (law T R)))
      ((ref T R m).prod (ref T R n)) := by
  have := law_finite T rp
  have h := permute m (law T R) n (law T R)
  exact ((insert_one T rp m).prod (insert_one T rp n)).comp
    (Measure.measurePreserving_swap.comp h)


end
end CoulombR12.Fork
