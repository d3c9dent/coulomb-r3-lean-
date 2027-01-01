import CoulombR12.Fork.Regular

/-! A closed encounter event for two unforced children. Launch times and velocity translations are independent coordinates, including for equal parents. -/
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

def valid (T R r : ℝ) :=
  {l : Launch | l.1 ∈ Icc 0 T ∧ r ≤ ‖l.2‖ ∧ ‖l.2‖ ≤ R}

lemma valid_closed (T R r : ℝ) : IsClosed (valid T R r) :=
  (isClosed_Icc.preimage continuous_fst).inter ((isClosed_le continuous_const continuous_snd.norm).inter
    (isClosed_le continuous_snd.norm continuous_const))

def gap (P : Density T) (X Y : ℝ → PhasePoint) (x y : R3) (z : (Launch × Launch) × ℝ) :=
  dist (child P X x z.1.1 z.2).1 (child P Y y z.1.2 z.2).1

theorem gap_cont (P : Density T) (f : Continuous X) (h : Continuous Y) (x y : R3) :
    Continuous (gap P X Y x y) :=
  (((child_cont P f x).comp (continuous_fst.fst.prodMk continuous_snd)).fst).dist
    (((child_cont P h y).comp (continuous_fst.snd.prodMk continuous_snd)).fst)

def meeting (P : Density T) (X Y : ℝ → PhasePoint) (x y : R3) (R p r : ℝ) :=
  {z : (Launch × Launch) × ℝ | z.1 ∈ valid T R r ×ˢ valid T R r ∧ z.2 ∈ Icc 0 T ∧ gap P X Y x y z ≤ p}

def hit (P : Density T) (X Y : ℝ → PhasePoint) (x y : R3) (R p r : ℝ) :=
  {z | ∃ t, (z,t) ∈ meeting P X Y x y R p r}

lemma meeting_closed (P : Density T) (f : Continuous X) (h : Continuous Y) (x y : R3) (R p r : ℝ) :
    IsClosed (meeting P X Y x y R p r) :=
  (((valid_closed T R r).prod (valid_closed T R r)).preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter (isClosed_le (gap_cont P f h x y) continuous_const))

lemma hit_closed (P : Density T) (f : Continuous X) (h : Continuous Y) (x y : R3) (R p r : ℝ) :
    IsClosed (hit P X Y x y R p r) := by
  let g (z : (Launch × Launch) × Icc (0:ℝ) T) := (z.1,z.2.val)
  have a : Continuous g := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  let B := g ⁻¹' meeting P X Y x y R p r
  have m : IsClosed B := (meeting_closed P f h x y R p r).preimage a
  have e : hit P X Y x y R p r = Prod.fst '' B := by
    ext z
    constructor
    · rintro ⟨t,j⟩
      exact ⟨(z,⟨t,j.2.1⟩),j,rfl⟩
    rintro ⟨⟨w,t⟩,j,rfl⟩
    exact ⟨t,j⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ m

def reorder (u : ℝ × Timed) : (Launch × Launch) × ℝ :=
  (((u.1,u.2.1.2),u.2.2),u.2.1.1)

lemma ordered : MeasurePreserving reorder volume volume :=
  ((Chart.unassoc ℝ R3 Launch).prod (MeasurePreserving.id (volume : Measure ℝ))).comp
    ((Chart.unassoc ℝ (R3 × Launch) ℝ).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (Measure.measurePreserving_swap.comp (Chart.assoc ℝ R3 Launch))))

lemma aims_of {z : Timed} (j : reorder (a,z) ∈ meeting P X Y x y R p r) :
    aims P X Y x y R p r a z :=
  ⟨⟨j.1.1.1,j.1.1.2.1,j.1.1.2.2,j.2.2⟩,⟨j.1.2.1,j.1.2.2.1,j.1.2.2.2,
    (dist_comm ..).le.trans j.2.2⟩,j.2.1⟩

end
end CoulombR12.Fork
