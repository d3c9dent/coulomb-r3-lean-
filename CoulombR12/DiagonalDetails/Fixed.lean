import CoulombR12.DiagonalDetails.Multiplicity

/-! The fixed-support diagonal estimate summed over both choices of the mutual edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DiagonalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Propagation
open CoulombR3.Section3
open Repeat Sync Reduction.Blocks Exterior Diagonal Repetition
variable {V : Type} [Fintype V] {J₀ : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : Rules V} {J : Family V} {k : Kernel V} {R : ℕ}
  {s T B Y L : ℝ}
variable {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E}

/-- The cost at fixed distinct exterior edges, including D' = ∅.
The kernel bound retains the geometric mean of the two configurations. -/
theorem fixed_outer {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    {C A U N ν : ℝ} {w w' : Sym2 V → ℝ}
    (tr : Along r J P) (D' : Family V)
    (env : Multi r J k s C (2*(L*A*Real.log N)) (U*N^(3*ν)) (joinedWeight w w'))
    (hc : 0 ≤ C) (hl : 0 ≤ L) (ha : 0 ≤ A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 ≤ N) (hv : 0 ≤ ν) (R : ℕ) :
    (∑ D ∈ J.powerset with outer r D = D', fibreWeight D k s) ≤
      ENNReal.ofReal (2*front C U T R * N^(3*ν) *
        (4*Real.exp (4*C)*L*A*Real.log N)^D'.card * walkLn R D'.card T *
        ∏ e ∈ D', Real.sqrt (w e * w' e)) := by
  let Q := J.powerset.filter fun D => outer r D = D'
  let F := N^(3*ν)
  let G := (4*Real.exp (4*C)*L*A*Real.log N)^D'.card * walkLn R D'.card T *
        ∏ e ∈ D', Real.sqrt (w e * w' e)
  have hf : 1 ≤ F := Real.one_le_rpow hn (by positivity)
  have h0 : 0 ≤ F := zero_le_one.trans hf
  have log := Real.log_nonneg hn
  have nn := walkLn_nonneg R D'.card (hs.trans ht)
  have hG : 0 ≤ G := by unfold G; positivity
  have h : ∀ D ∈ Q, fibreWeight D k s ≤ ENNReal.ofReal (front C U T R * F * G) := by
    intro D hD
    obtain ⟨q,eq⟩ := Finset.mem_filter.mp hD
    apply (support_cost tr (Finset.mem_powerset.mp q) env hc (by positivity)
      (mul_nonneg hu h0) (fun e => Real.sqrt_nonneg _) hs ht R).trans
    rw [eq]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (mul_le_mul_of_nonneg_right (front_scale R hf) hG)
    unfold G joinedWeight
    rw [show perEdge C (2*(L*A*Real.log N)) = 4*Real.exp (4*C)*L*A*Real.log N by
      unfold perEdge; ring]
    exact le_of_eq (by ring)
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have card : (Q.card:ℝ≥0∞) ≤ 2 := by exact_mod_cast lifts tr D'
  refine (mul_le_mul' card le_rfl).trans ?_
  rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold G F
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end
end CoulombR12.DiagonalDetails
