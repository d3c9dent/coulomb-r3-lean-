import CoulombR12.Returns.Outgoing

/-! The half-open cubes at physical scale p, including the boundary convention and a uniform list of 27 neighbours. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CubeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

abbrev Index := Fin 3 → ℤ
abbrev Choice := Fin 3 → Fin 3

def cube (p : ℝ) (x : R3) : Index := fun i => ⌊x i / p⌋
def offset (a : Choice) : Index := fun i => ((a i).val:ℤ) - 1

theorem choices : Fintype.card Choice = 27 := by
  simp [Choice]

theorem measurable_cube (p : ℝ) : Measurable (cube p) := by
  apply Measurable.of_eval
  intro i
  have l : Continuous (fun x : R3 => x i) := by fun_prop
  exact (l.measurable.div_const p).floor

lemma interval (hp : 0 < p) (x : R3) (i : Fin 3) :
    cube p x i * p ≤ x i ∧ x i < (cube p x i + 1)*p :=
  ⟨(le_div_iff₀ hp).mp (Int.floor_le _),(div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)⟩

theorem diameter (hp : 0 < p) (eq : cube p x = cube p y) :
    dist x y ≤ Real.sqrt 3*p := by
  have b (i : Fin 3) : ‖(x-y) i‖ ≤ p := by
    have h := interval hp x i
    rw [eq] at h
    have l := interval hp y i
    rw [PiLp.sub_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by norm_num)]
  refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (b i) 2)).trans_eq ?_
  simp

lemma difference (hp : 0 < p) (h : dist x y ≤ p) (i : Fin 3) :
    cube p y i - cube p x i ≤ 1 := by
  rw [dist_eq_norm] at h
  have l := (PiLp.norm_apply_le (x-y) i).trans h
  rw [PiLp.sub_apply,Real.norm_eq_abs,abs_le] at l
  have f : (cube p y i:ℝ) < (cube p x i:ℝ) + 2 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith [interval hp x i,interval hp y i]
  have g : cube p y i < cube p x i + 2 := by exact_mod_cast f
  omega

theorem neighbors (hp : 0 < p) (h : dist x y ≤ p) :
    ∃ j : Choice, cube p y = cube p x + offset j := by
  have a (i : Fin 3) := difference hp h i
  have b (i : Fin 3) := difference hp ((dist_comm y x).le.trans h) i
  let j : Choice := fun i => ⟨(cube p y i - cube p x i + 1).toNat,by
    have := a i; have := b i; omega⟩
  refine ⟨j,?_⟩
  funext i
  simp only [j,Pi.add_apply,offset]
  have := b i
  omega

end
end CoulombR12.CubeDetails
