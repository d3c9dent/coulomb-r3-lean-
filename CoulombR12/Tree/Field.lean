import CoulombR12.Fan.Chords
import CoulombR3.Section2.RoughProposition

/-! The actual field on a full rescaled interval, extended by zero at negative times. The tree arguments used here have no global shooting hypothesis. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12.Tree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a b T s t x₀ C M A q N R D r δ η p c d : ℝ} {B : RoughSpatialField} {P : Density T}
    {Q : Set PhasePoint} {x v w z : R3}

structure Regular (B : RoughSpatialField) (a T : ℝ) : Prop where
  origin : 0 ∈ Icc (-a) T
  sym : ∀ t ∈ Icc (-a) T, ∀ z x y, ⟪B.spatial t z x,y⟫ = ⟪x,B.spatial t z y⟫
  neg : ∀ t ∈ interior (Icc (-a) 0), ∀ x, ContinuousAt (uncurry B.spatial) (t,x)
  pos : ∀ t ∈ interior (Icc 0 T), ∀ x, ContinuousAt (uncurry B.spatial) (t,x)

theorem regular (P : Density T) (ap : 0 ≤ a) (tp : 0 ≤ T) :
    Regular (Window.canonical P) a T := by
  refine ⟨⟨neg_nonpos.mpr ap,tp⟩,fun t _ => Local.canonical_sym P t,?_,?_⟩
  · intro t ht x
    rw [interior_Icc] at ht
    apply (continuousAt_const (y := (0 : R3 →L[ℝ] R3))).congr
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds ht.2)] with p hp
    have hn : p.1 ∉ Icc 0 T := fun h => not_lt.mpr h.1 hp
    simp [uncurry,Window.canonical,RoughFieldData.extend,hn]
  · intro t ht x
    have mem : Icc 0 T ×ˢ (univ : Set R3) ∈ nhds (t,x) :=
      prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem
    apply (P.cj.continuousAt mem).congr
    filter_upwards [mem] with p hp
    have h : p.1 ∈ Icc 0 T := hp.1
    simp [uncurry,Window.canonical,RoughFieldData.extend,h]

def d₀ : ℝ := 10^(-(6:ℤ))*Fan.η
def μ₀ : ℝ := d₀/100
def μ₁ : ℝ := 10^(-(6:ℤ))*μ₀
def ι₀ : ℝ := μ₀/100
def initial : ℝ := Fan.η/100
lemma pos : 0 < d₀ := by norm_num [d₀,Fan.η]
lemma long_le : d₀ ≤ roughD0 := by norm_num [d₀,Fan.η,roughD0]
lemma short_le : d₀ ≤ Initial.ud := by norm_num [d₀,Fan.η,Initial.ud]
lemma short_eq : Fan.γ₀ = d₀/10 := by norm_num [Fan.γ₀,d₀,Fan.η]
/-- The strengthened exponent in the tree comparison, keeping d₀ and all rank cutoffs fixed. -/
def reserve : ℝ := 5*d₀
lemma reserve_long : reserve ≤ roughD0 := by norm_num [reserve,d₀,Fan.η,roughD0]
lemma reserve_short : reserve ≤ Initial.ud := by norm_num [reserve,d₀,Fan.η,Initial.ud]
lemma reserve_base : d₀ ≤ reserve := by unfold reserve; linarith [pos]
lemma relax (h : 1 ≤ N) (s : 0 ≤ r) :
    ENNReal.ofReal (N ^ (-reserve * r)) ≤ ENNReal.ofReal (N ^ (-d₀ * r)) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h
    (mul_le_mul_of_nonneg_right (neg_le_neg reserve_base) s))
lemma radius_eq (h : 0 < N) : roughDelta N ^ (150:ℝ) = N^(-(1/20:ℝ)) := by
  rw [roughDelta,←Real.rpow_mul h.le]
  norm_num

theorem weaker (h : 1 ≤ N) (s : 0 ≤ r) :
    ENNReal.ofReal (N ^ (-roughD0 * r)) ≤ ENNReal.ofReal (N ^ (-reserve * r)) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h
    (mul_le_mul_of_nonneg_right (neg_le_neg reserve_long) s))

end
end CoulombR12.Tree
