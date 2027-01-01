import CoulombR12.AdjacentDetails.Bin

/-! No time choices are lost in the countable decomposition. The zero gap lies in a proper linear hyperplane and hence is null. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AdjacentDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CycleBox CycleTime CycleSpeed
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j k o l w : V}
    {D C d Y u r s h b P : ℝ} {K : Set PhasePoint} {Z : V → Motion}
    {p q J x : V → ℝ} {G : Set (V → ℝ)}

theorem diagonal (c : Circuit V) (k : V) :
    ∀ᵐ t : V → ℝ, 0 < Lag.gap c t k := by
  let S : Submodule ℝ (V → ℝ) :=
    { carrier := {t | t (c.after k) = t k}
      zero_mem' := rfl
      add_mem' := fun {x y} ex ey => congrArg₂ (· + ·) (show x _ = x _ from ex)
        (show y _ = y _ from ey)
      smul_mem' := fun a x ex => congrArg (a • ·) (show x _ = x _ from ex) }
  have proper : S ≠ ⊤ := by
    intro e
    let y : V → ℝ := fun v => if v = k then 1 else 0
    have b : y ∈ S := by rw [e];exact Submodule.mem_top
    change y (c.after k) = y k at b
    simp [y,c.after_ne k] at b
  have z := Measure.addHaar_submodule volume S proper
  filter_upwards [compl_mem_ae_iff.mpr z] with t ht
  exact abs_pos.mpr (sub_ne_zero.mpr ht)

def bins (c : Circuit V) (G : Set (V → ℝ)) (k : V) (C D : ℝ) (n : ℕ) :=
  G ∩ (CycleSum.high c k (Adjacent.bin 1 n*D) ∩ CycleSum.onGap c k (C*(Adjacent.bin 1 n*D)))

theorem cover (a : Ready c K Z p q J D C G) (k : V) :
    G =ᵐ[volume] ⋃ n, bins c G k C D n := by
  filter_upwards [diagonal c k] with t ht
  constructor
  · intro h
    apply mem_iUnion.mpr
    rcases le_or_gt D (Lag.gap c t k) with l|l
    · exact ⟨0,h,by simpa only [CycleSum.high,mem_ofPred_eq,Adjacent.bin,pow_zero,div_one,one_mul] using l,
        by simpa only [CycleSum.onGap,Lag.gap,mem_ofPred_eq,Adjacent.bin,pow_zero,div_one,one_mul] using
          a.span t h (c.after k) k⟩
    obtain ⟨n,m,g⟩ := exists_nat_pow_near ((one_le_div ht).mpr l.le) (by norm_num : (1:ℝ)<2)
    refine ⟨n+1,h,?_,?_⟩
    · change 1/(2:ℝ)^(n+1)*D ≤ Lag.gap c t k
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm (Lag.gap ..)]
      exact ((div_lt_iff₀ ht).mp g).le
    change Lag.gap c t k ≤ C*(1/(2:ℝ)^(n+1)*D)
    rw [pow_succ',div_mul_eq_mul_div,one_mul,←mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ = 2 * (2^n * Lag.gap c t k) := by ring
      _ ≤ C*D := mul_le_mul a.cp ((le_div_iff₀ ht).mp m) (by positivity) (by linarith [a.cp])
  intro e
  obtain ⟨n,w⟩ := mem_iUnion.mp e
  exact w.1

end
end CoulombR12.AdjacentDetails
