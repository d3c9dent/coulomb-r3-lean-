import CoulombR12.Singular.Planes

/-! An explicit three-interval cover from the exclusion of four separated times, including zero radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

def Three (E : Set ℝ) (s : ℝ) : Prop :=
  ∃ x y z : ℝ, E ⊆ Icc (x-s) (x+s) ∪ Icc (y-s) (y+s) ∪ Icc (z-s) (z+s)

lemma apart {s a b : ℝ} (h : b ∉ Icc (a-s) (a+s)) :
    s < |a-b| := by
  by_contra! p
  rcases abs_le.mp p with ⟨l,r⟩
  exact h ⟨by linarith,by linarith⟩

theorem three_of_pack (ob : ∀ f : Fin 4 → ℝ, (∀ i, f i ∈ E) →
    (∀ i j, i ≠ j → s < |f i - f j|) → False) : Three E s := by
  by_contra h
  have step (x y z : ℝ) : ∃ t ∈ E,
      s < |x-t| ∧ s < |y-t| ∧ s < |z-t| := by
    have n : ¬ E ⊆ Icc (x-s) (x+s) ∪ Icc (y-s) (y+s) ∪ Icc (z-s) (z+s) :=
      fun p => h ⟨x,y,z,p⟩
    obtain ⟨t,m,r⟩ := not_subset.mp n
    exact ⟨t,m,apart (fun g => r (.inl (.inl g))),apart (fun g => r (.inl (.inr g))),
      apart (fun g => r (.inr g))⟩
  obtain ⟨w,hw,_⟩ := step 0 0 0
  obtain ⟨x,hx,a,_⟩ := step w w w
  obtain ⟨y,hy,b,c,_⟩ := step w x x
  obtain ⟨z,hz,d,e,f⟩ := step w x y
  apply ob ![w,x,y,z]
  · intro i
    fin_cases i <;> simp [hw,hx,hy,hz]
  intro i j ne
  fin_cases i <;> fin_cases j <;> first
    | exact (ne rfl).elim
    | assumption
    | rwa [abs_sub_comm]

lemma Three.volume (g : Three E s) (p : 0 ≤ s) : volume E ≤ ENNReal.ofReal (6*s) := by
  obtain ⟨x,y,z,h⟩ := g
  refine (measure_mono h).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans_eq ?_))
  simp only [Real.volume_Icc,show ∀ t, t+s-(t-s) = 2*s by intro t;ring]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end CoulombR12.SingularTimes
