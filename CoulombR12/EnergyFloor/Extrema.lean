import CoulombR12.ImpulseDetails.Total
import CoulombR12.ImpulseDetails.External

/-! Relative energy is continuous on the closed piece. Its oscillation is achieved by one minimum and one maximum, including singleton pieces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.EnergyFloor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open ImpulseDetails
variable {k : ℕ} {S : GroupSystem k} {Q U M t g L G : ℝ} {i j : Fin k}
set_option synthInstance.maxSize 8192

theorem continuous (S : GroupSystem k) : ContinuousOn S.H_val S.J := by
  have m : ContinuousOn S.uMean S.J :=
    (continuousOn_const (c:=(k:ℝ)⁻¹)).smul (continuousOn_finsetSum Finset.univ fun i _ => S.hu_cont i)
  exact ((continuousOn_const (c:=(1/2:ℝ))).mul (continuousOn_finsetSum Finset.univ fun i _ =>
    ((S.hu_cont i).sub m).norm.pow 2)).add ((continuousOn_const (c:=S.N⁻¹)).mul (S.S_nu_continuousOn 1))

theorem extrema (S : GroupSystem k) :
    ∃ a ∈ S.J, ∃ b ∈ S.J,
      sInf (S.H_val '' S.J) = S.H_val a ∧ sSup (S.H_val '' S.J) = S.H_val b ∧
      oscillation S = S.H_val b - S.H_val a ∧
      ∀ t ∈ S.J, S.H_val t ∈ Icc (S.H_val a) (S.H_val b) := by
  obtain ⟨a,ha,lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr S.ht) (continuous S)
  obtain ⟨b,hb,hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr S.ht) (continuous S)
  refine ⟨a,ha,b,hb,?_,?_,?_,fun _ ht => ⟨lo ht,hi ht⟩⟩
  · apply IsLeast.csInf_eq
    exact ⟨mem_image_of_mem _ ha,by rintro _ ⟨t,ht,rfl⟩;exact lo ht⟩
  · apply IsGreatest.csSup_eq
    exact ⟨mem_image_of_mem _ hb,by rintro _ ⟨t,ht,rfl⟩;exact hi ht⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨(a,b),⟨ha,hb⟩,abs_of_nonneg (sub_nonneg.mpr (lo hb))⟩,?_⟩
  rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
  change |S.H_val t - S.H_val s| ≤ S.H_val b - S.H_val a
  rw [abs_le]
  exact ⟨by rw [neg_sub];exact sub_le_sub (lo ht) (hi hs),sub_le_sub (hi ht) (lo hs)⟩

theorem identity (S : GroupSystem k) :
    sInf (S.H_val '' S.J) = sSup (S.H_val '' S.J) - oscillation S := by
  obtain ⟨a,_,b,_,lo,hi,w,_⟩ := extrema S
  rw [lo,hi,w,sub_sub_cancel]

end
end CoulombR12.EnergyFloor
