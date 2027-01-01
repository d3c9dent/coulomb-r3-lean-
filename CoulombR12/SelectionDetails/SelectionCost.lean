import CoulombR12.SelectionDetails.Shifts

/-! Use the shifted sums to pay the two selection tests with their different powers of N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SelectionDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m K R n q : ℕ}
  {N δ α ε c B L : ℝ}
local notation "Graph" => ConnStampedSubgraph G (Fin m)

variable {W : ConnStampedSubgraph G (Fin m) → ℝ} {A₀ : G.Subgraph}
    {F : Finset (Sym2 V)} {a s : ℕ → ℝ}

lemma class_weights (hn : 1 < N) (hp : 0 < α) (hr : α*R < 1)
    (h : Class F A₀ W R K N δ α a s) :
    (∀ g, 0 ≤ a g) ∧ (∀ g, 0 ≤ s g) ∧ ∀ g ≤ R, a g ≤ N := by
  have np : 0 < N := by linarith
  rcases h with ⟨q,_,_,_,rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨fun g => by unfold plain29;split <;> norm_num,fun _ => by positivity,?_⟩
    intro g _
    unfold plain29
    split <;> linarith
  · refine ⟨fun _ => by unfold tilt29;positivity,fun _ => by positivity,?_⟩
    intro g hg
    apply le_trans (b:=N^(1:ℝ)) _ (Real.rpow_one _).le
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    exact le_trans (mul_le_mul_of_nonneg_left
      (le_trans (sub_le_self _ (Nat.cast_nonneg _)) (by exact_mod_cast hg)) hp.le) hr.le

theorem cost (F : Finset (Sym2 V)) (A : G.Subgraph) (W : Graph → ℝ) (hw : ∀ X, 0 ≤ W X)
    (hn : 1 < N) (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (gap : ∀ j < R, α < rankThreshold K δ j - rankThreshold K δ (j+1))
    (hp : 0 < α) (hr : α*R < 1) (hz : ∀ j ≤ R, rankSum F W j ≤ N ^ rankThreshold K δ j)
    (a s : ℕ → ℝ) (cases : Class F A W R K N δ α a s)
    (low : N^(-30:ℝ) ≤ selectionZ F A R a W) (ε : ℝ) (n : ℕ) :
    selectionBound F A R n a W (cutoff29 N α ε (rankThreshold K δ)) s ≤
      fee R n (N^(-ε)+N^(-9:ℝ)) (N^(-min (1/(K:ℝ)) (2*α))) := by
  have np : 0 < N := by linarith
  have zp := (Real.rpow_pos_of_pos np _).trans_le low
  obtain ⟨ha,hs,ham⟩ := class_weights hn hp hr cases
  obtain ⟨fwd,rev⟩ := shifts F A W hw hn hk hd hu gap hp hz a s cases
  apply budget _ _ _ _ _ _ _ _ (by positivity) zp
  · intro g hg j hj
    unfold cutoff29
    rw [add_mul]
    split
    next h =>
      have z := ((spec_le29 F A W hw (g+j)).trans (hz _ hj)).trans
        (Real.rpow_le_rpow_of_exponent_le hn.le h)
      exact (steep hn (ham g hg) z (specifiedRankSum_nonneg hw _) low).trans
        (le_add_of_nonneg_left (by positivity))
    next =>
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      have le : a g * specifiedRankSum F A W (g+j) ≤ up F A W R a j := by
        unfold up
        have e := Finset.single_le_sum
          (f:=fun i => if i+j ≤ R then a i * specifiedRankSum F A W (i+j) else 0)
          (s:=Finset.range (R+1)) (fun i _ => by
            split
            · exact mul_nonneg (ha i) (specifiedRankSum_nonneg hw _)
            · exact le_rfl)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hg))
        rwa [ite_eq_left hj] at e
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      refine (le.trans (fwd j)).trans ?_
      rw [mul_right_comm (N^(-ε)),←Real.rpow_add np]
      exact le_of_eq (by ring_nf)
  · intro g hg i _ hi
    refine le_trans ?_ (rev i hi)
    unfold down
    refine Finset.single_le_sum (f:=fun k => a k * s k *
      specifiedRankSumInt F A W ((k:ℤ)-i)) ?_ (Finset.mem_range.mpr (Nat.lt_succ_of_le hg))
    intro k _
    apply mul_nonneg (mul_nonneg (ha k) (hs k))
    unfold specifiedRankSumInt
    split
    · exact specifiedRankSum_nonneg hw _
    · exact le_rfl

end
end CoulombR12.SelectionDetails
