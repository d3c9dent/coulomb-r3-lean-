import CoulombR12.ShortPaths.Moments

/-! All three bounds for short spans from the actual closed-hit event via the scale-by-scale product moments to the final one-seventh power. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct ScalePaths

def charge (B : IntervalBackground) (s b R C : ℝ) (X Y : ℝ → PhasePoint) (Q : ι → ℝ)
    [Fintype ι] (k : ℕ) :=
  C * b^(2*k)*Real.sqrt b +
    ∑ a : Fin (k+1) → ι, b^(2*(k+1)) * (moment B s b R X Y Q a).toReal

def combined (C N b : ℝ) (k : ℕ) :=
  C * (N*b^2)^k * (Real.sqrt b + Real.log N^(k+1)*b*N^(1/3:ℝ))

theorem short_span (B : IntervalBackground) (R K : ℝ) (hR : B.C0+B.Emax ≤ R)
    (k : ℕ) (hk : 1 ≤ k) (ku : k+1 ≤ 300) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
    ∃ (n : ℕ) (Q : Option (Fin n) → ℝ), Grid (Fan.scale N) Q ∧
    (Fintype.card (Option (Fin n)) : ℝ) ≤ countFactor * Real.log N ∧
    ∀ s X Y, Pair B s (Fan.scale N) R N K X Y k →
    let b := Fan.scale N
    N^k * (law B k).real (allHits B s b X Y k) ≤ N^k * charge B s b R C X Y Q k ∧
    N^k * charge B s b R C X Y Q k ≤ combined C N b k ∧ combined C N b k ≤ N^(-(1/7:ℝ)) := by
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  obtain ⟨D,dp,m⟩ := moments B R K rn k hk
  let C := max (shortCost B R k) (countFactor^(k+1)*D)
  have cp : 0 < C := lt_max_of_lt_right (mul_pos (pow_pos count_pos _) dp)
  refine ⟨C,cp,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),PathDetails.list_cost C k ku] with N hn paid
  have h1 : 1 ≤ N := by linarith
  have np := zero_lt_one.trans_le h1
  obtain ⟨n,Q,g,card⟩ := grids hn
  refine ⟨n,Q,g,card,?_⟩
  intro s X Y h b
  have bp : 0 < b := Real.rpow_pos_of_pos np _
  have bu : b ≤ 1 := Fan.scale_le_one h1
  have paid₀ := m N b h1 bp bu _ Q g s X Y h
  have fin (a : Fin (k+1) → Option (Fin n)) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (paid₀ a)
  refine ⟨mul_le_mul_of_nonneg_left ((sum hR bp bu g hk h fin).trans ?_) (pow_nonneg np.le k),
    paid _ (fun a => (moment B s b R X Y Q a).toReal) D (countFactor^(k+1)) dp.le
      (le_max_right _ _) (assignments k card) ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..)
      (pow_nonneg bp.le _)) (Real.sqrt_nonneg _)) le_rfl
  · intro a
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (paid₀ a)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

end
end CoulombR12.ShortPaths
