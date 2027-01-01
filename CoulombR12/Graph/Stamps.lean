import CoulombR12.Graph.Law
import CoulombR12.Graph.Variable

/-! For a fixed prefix every bin is measurable, and their masses
sum exactly to the new graph mass. Each varies continuously. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {r₀ : Settings} {E : Set ℝ}

namespace Setup
variable (H : Setup P)
include H
open CoulombR3.Section3

theorem finite (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :
    IsFiniteMeasure (law B r e t) := by
  let := (H.omega B r e).finite
  unfold law uniform
  split <;> exact ⟨by
    rw [smul_apply,smul_eq_mul]
    finiteness⟩

theorem continuous_law (hP : IsPhysicalSystem B S w s P) (r : Settings)
    (e : LocalEdge P) (E : Set ℝ) :
    ContinuousOn (fun t => (law B r e t).real E) (Icc 0 P.t₁) := by
  let := (H.omega B r e).finite
  let := (H.omega B r e).null
  by_cases tag : marked B r.ψ e
  · simp only [law,tag,ite_true]
    exact continuousOn_const
  exact ((H.continuous_ratio hP r e).mul
    (PrefixMass.cont (e.omega B.T r.Tbar r.A) E).continuousOn).congr
      (fun _ ht => H.plain tag ht E)

theorem sum_stamps (B : VlasovBackground) (r : Settings) (e : LocalEdge P)
    (ht : t ∈ Icc 0 P.t₁) (h : 3 ≤ N) :
    ∑ i, (law B r e t).real (bin B.T h i) = total B r e t := by
  let := H.finite B r e t
  have a : Pairwise (Disjoint on bin B.T h) := by
    intro i j ne
    exact disjoint_left.mpr fun x u v => ne
      ((show wordBin B.T h x = i from u).symm.trans v)
  have b : (⋃ i, bin B.T h i) = univ := by
    exact eq_univ_of_forall fun t => mem_iUnion.mpr ⟨wordBin B.T h t,rfl⟩
  rw [← measureReal_iUnion_fintype a (bin_meas B.hT h),b,H.actual B r e ht]

theorem ordinary_sum (B : VlasovBackground) (r : Settings) (e : LocalEdge P)
    (ht : t ∈ Icc 0 P.t₁) (off : ¬marked B r.ψ e) (h : 3 ≤ N) :
    ∑ i, ratio B r e t * PrefixMass.mass (e.omega B.T r.Tbar r.A) (bin B.T h i) t =
       raised B r e t := by
  simp_rw [← H.plain off ht]
  rw [H.sum_stamps B r e ht,total,ite_eq_right off]

end Setup
end Passages.Graph
end
end CoulombR12
