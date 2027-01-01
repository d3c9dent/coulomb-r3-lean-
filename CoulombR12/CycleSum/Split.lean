import CoulombR12.CycleSum.Real

/-! Split the third gap at the speed threshold and sum the tail in bins of ratio four. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleSum
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}
variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}
  {Y M x₀ y₀ : ℝ}

def onGap (c : Circuit V) (k : V) (x : ℝ) :=
  {t : V → ℝ | Lag.gap c t k ≤ x}

def high (c : Circuit V) (k : V) (x : ℝ) :=
  {t : V → ℝ | x ≤ Lag.gap c t k}

lemma on_m (c : Circuit V) (k : V) (x : ℝ) : MeasurableSet (onGap c k x) :=
  measurableSet_le (((measurable_pi_apply (c.after k)).sub (measurable_pi_apply k)).abs) measurable_const

lemma high_m (c : Circuit V) (k : V) (x : ℝ) : MeasurableSet (high c k x) :=
  measurableSet_le measurable_const (((measurable_pi_apply (c.after k)).sub (measurable_pi_apply k)).abs)

lemma cover (c : Circuit V) (k : V) (dp : 0 < D) (cp : 4 ≤ C) (lp : 0 < δ) :
    G ⊆ (G ∩ onGap c k (C*(δ*D))) ∪
      ⋃ n : ℕ, G ∩ (high c k ((4^n*δ)*D) ∩ onGap c k (C*((4^n*δ)*D))) := by
  intro t ht
  by_cases e : Lag.gap c t k ≤ C*(δ*D)
  · exact Or.inl ⟨ht,e⟩
  have r : δ*D ≤ Lag.gap c t k := (le_mul_of_one_le_left (by positivity)
    (by linarith : 1 ≤ C)).trans (not_le.mp e).le
  obtain ⟨n,l,b⟩ := exists_nat_pow_near ((one_le_div (by positivity : 0 < δ*D)).mpr r)
    (by norm_num : (1:ℝ) < 4)
  refine Or.inr (mem_iUnion.mpr ⟨n,ht,?_,?_⟩)
  · change 4^n*δ*D ≤ _
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp l
  exact ((div_lt_iff₀ (by positivity)).mp b).le.trans (by
    rw [pow_succ',mul_assoc,mul_assoc];gcongr)

lemma sum (yn : 0 ≤ Y) :
    ENNReal.ofReal Y + (∑' n : ℕ, ENNReal.ofReal (Y*(1/2:ℝ)^n)) = ENNReal.ofReal (3*Y) := by
  have u := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (u.mul_left Y),
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add yn (by norm_num;positivity)]
  congr 1
  ring

lemma step {x y δ : ℝ} (dp : 0 < δ) (n : ℕ)
    (h : total q ^ 2 * (x*y) ≤ δ*Y^2) :
    total q ^ 2 * (x*(4^n*δ) * (y/(4^n*δ)^2)) ≤ (Y*(1/2:ℝ)^n)^2 := by
  calc
    _ = total q^2 * (x*y) / (4^n*δ) := by field_simp
    _ ≤ δ*Y^2 / (4^n*δ) := by gcongr
    _ = _ := by
      rw [mul_pow,← pow_mul,mul_comm n 2,pow_mul,show (1/2:ℝ)^2=4⁻¹ by norm_num,inv_pow]
      field_simp

end
end CoulombR12.CycleSum
