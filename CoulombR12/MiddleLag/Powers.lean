import CoulombR12.MiddleLag.Band

/-! The two medium-lag bands lose powers 0.92 and 0.84 before the small speed factors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MiddleLag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (cost raw raw_m edge active upper keep Borel kept_m)
variable (F : FlowData a T) (i j : Bin n C) {E : ℝ}

lemma cheap (n₁ : 1 ≤ N) :
    ((gap N)⁻¹)^3/(cut N)^2 * LaunchPrice.split N ≤ pay N ∧
    ((LaunchPrice.split N)⁻¹)^3/(cut N)^2 * 2 ≤ 2*pay N := by
  have p := zero_lt_one.trans_le n₁
  unfold gap cut LaunchPrice.split
  simp only [←Real.rpow_neg p.le,←Real.rpow_mul_natCast p.le,←Real.rpow_sub p,
    ←Real.rpow_add p]
  constructor
  · apply LaunchPrice.power_le n₁
    norm_num [Tree.μ₀,Tree.d₀,Fan.η,Initial.ud]
  rw [mul_comm _ (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply LaunchPrice.power_le n₁
  norm_num [Tree.μ₀,Tree.d₀,Fan.η,Initial.ud]

lemma lag_le (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) : |t-s| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2,ht.1,ht.2,F.haT,F.hT]

lemma total (n₁ : 1 ≤ (n:ℝ)) (cn : 0 ≤ C) (fi : fine i) (fj : fine j)
    (dp : 0 < d) (rn : 0 ≤ r) (x z : PhasePoint) :
    cost (Icc (-a) T) (band F i j d r x z) ≤
      ENNReal.ofReal (4 * fixed C * ((d⁻¹)^3/(cut n)^2*r)) := by
  have m := price_nn C dp.le n
  rw [PairIntegral.times (band_m ..)]
  refine (setLIntegral_mono measurable_const
    (fun s hs => at_time F i j n₁ cn fi fj hs dp r x z)).trans ?_
  rw [setLIntegral_const,Real.volume_Icc,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (show T- -a ≤ 2 by linarith [F.haT,F.hT])
    (show 0 ≤ price C d n*(2*r) by positivity)).trans_eq ?_
  rw [price]
  ring

def pair (x z : PhasePoint) : PairIntegral.Pair := fun y s t =>
  band F i j (gap n) (LaunchPrice.split n) x z y s t +
    band F i j (LaunchPrice.split n) 2 x z y s t

lemma pair_m (x z : PhasePoint) : Borel (pair F i j x z) :=
  (band_m ..).add (band_m ..)

lemma covers (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (low : gap n ≤ |t-s|) (high : |t-s| ≤ Local.localTime F.toDensity.M) (x y z : PhasePoint) :
    raw F i j x z y s t ≤ pair F i j x z y s t := by
  rcases le_total |t-s| (LaunchPrice.split n) with l|l
  · unfold pair band keep
    rw [ite_eq_left (And.intro low ⟨l,high⟩)]
    exact le_add_right le_rfl
  unfold pair band keep
  rw [ite_eq_left (And.intro l ⟨lag_le F hs ht,high⟩)]
  exact le_add_left le_rfl

end
end CoulombR12.MiddleLag
