import CoulombR12.OrdinaryScale.Range

/-! The ordinary density in the stated dyadic units and with its indicator. One logarithm suffices. -/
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

def coefficient (T a R A : ℝ) := 16 * (1 + TreeVolume.markFee T a R A)

theorem log_bound (l : Spread.Sample N c R T a A) (hp : 0 < p) (hq : 0 < q) :
    TwoFee.fee N T a A R * TwoFee.unit p q ≤
      ENNReal.ofReal (coefficient T a R A * Real.log N / (p^3*q)) := by
  have paid := zero_le_one.trans l.paid
  unfold TwoFee.fee TwoFee.unit
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) paid),← div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold coefficient Spread.fee
  linarith only [one_lt_log_of_three_le l.big]

theorem source (_l : Spread.Sample N c R T a A)
    (nz : TreeVolume.free N c R a T A (t,y) ≠ 0) :
    let z := (pre (t,y)).2
    z ∈ FreePin.phase N c R ∧
      TreeVolume.rate N a (blockLen T N) A T (t,z) ≠ 0 ∧ y = castPin t z := by
  have eq : y = castPin t (pre (t,y)).2 := by simp [castPin,pre]
  unfold TreeVolume.free at nz
  split at nz
  · exact ⟨by assumption,nz,eq⟩
  contradiction

/-- All support and scale information on a single bin, with the negative-time
preimage built into the density itself. -/
theorem markdensity (l : Spread.Sample N c R T a A)
    (v : Bin N (pre (t,y)).2 p q) :
    TreeVolume.free N c R a T A (t,y) ≤
      (Lag.box ((R+4)*p) ((R+4)*q)).indicator
        (fun _ => ENNReal.ofReal (coefficient T a R A * Real.log N / (p^3*q))) y ∧
    (TreeVolume.free N c R a T A (t,y) ≠ 0 → Ranges N c R a T t p q) := by
  by_cases nz : TreeVolume.free N c R a T A (t,y) = 0
  · exact ⟨nz.le.trans bot_le,fun f => (f nz).elim⟩
  obtain ⟨m,b,eq⟩ := source l nz
  have s := ranges l v m b
  obtain ⟨test,price⟩ := ordinary_signed l v le_rfl (Or.inl eq) nz
  rw [Set.indicator_of_mem (Lag.box_mem.mpr test)]
  exact ⟨price.trans (log_bound l ((div_pos l.min l.pn).trans_le s.2.1)
    ((Real.rpow_pos_of_pos l.pn _).trans_le s.2.2.2.1)),fun _ => s⟩

theorem select (l : Spread.Sample N c R T a A)
    (nz : TreeVolume.free N c R a T A (t,y) ≠ 0) :
    ∃ i j : ℤ, Bin N (pre (t,y)).2 (2^i) (2^j) ∧ Ranges N c R a T t (2^i) (2^j) := by
  obtain ⟨m,b,_⟩ := source l nz
  obtain ⟨i,j,v⟩ := dyadic l m
  exact ⟨i,j,v,ranges l v m b⟩

end
end CoulombR12.OrdinaryScale
