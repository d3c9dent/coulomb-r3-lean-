import CoulombR12.TwoFee.Signed

/-! Dyadic upper endpoints keep the physical lower bounds and the ratio of position to velocity scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.OrdinaryScale
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open TreeVolume Restoration TwoFee
variable {N c R a T A t p q : ℝ} {z y : PhasePoint}

def Ranges (N c R a T t p q : ℝ) :=
  t ∈ Icc (-a) T ∧ c/N ≤ p ∧ p ≤ 2*R ∧ N^(-(1/3:ℝ)) ≤ q ∧ q ≤ 2 ∧ p ≤ 2*(R+4)*q

theorem ranges (l : Spread.Sample N c R T a A) (v : Bin N z p q)
    (m : z ∈ FreePin.phase N c R)
    (nz : TreeVolume.rate N a (blockLen T N) A T (t,z) ≠ 0) : Ranges N c R a T t p q := by
  obtain ⟨ht,pt⟩ := l.actual m nz le_rfl
  have u : TreeVolume.scale N z ≤ 1 := min_le_left ..
  refine ⟨ht,m.1.trans v.p₁,v.p₂.trans (by gcongr; exact m.2.1),
    pt.low.trans v.q₁,v.q₂.trans (by linarith),?_⟩
  rw [mul_assoc]
  exact v.p₂.trans (mul_le_mul_of_nonneg_left (pt.order.trans
    (mul_le_mul_of_nonneg_left v.q₁ (by linarith [l.rad]))) (by norm_num))

theorem upper {x : ℝ} (hx : 0 < x) : ∃ i : ℤ, x ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 2*x := by
  obtain ⟨i,h,g⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ) < 2)
  refine ⟨i+1,g.le,?_⟩
  rw [zpow_add₀ (by norm_num),zpow_one,mul_comm]
  gcongr

theorem dyadic (l : Spread.Sample N c R T a A)
    (m : z ∈ FreePin.phase N c R) :
    ∃ i j : ℤ, Bin N z (2^i) (2^j) := by
  obtain ⟨i,b,k⟩ := upper ((div_pos l.min l.pn).trans_le m.1)
  obtain ⟨j,f,g⟩ := upper (Spread.physical_mark l.big l.rad l.min m).qp
  exact ⟨i,j,b,k,f,g⟩

end
end CoulombR12.OrdinaryScale
