import CoulombR12.Fan.Path

/-! Summing paths of lengths 2 through 300, with at most N^(d-1) ordered lists for each length. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

def unitPrice (N : ℝ) (d : ℕ) := 8*smallCost N*largeCost N^(d-2)

lemma unitPrice_nn (h : 0 < N) (d : ℕ) : 0 ≤ unitPrice N d := by
  unfold unitPrice
  positivity [small_pos h,large_pos h]

lemma length_sum (h : 1 ≤ N) (d : ℕ) (w : d ∈ Finset.Icc 2 300) :
    N^(d-1) * unitPrice N d ≤ 8*N^(-ud/2) := by
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp w
  have p := zero_lt_one.trans_le h
  rw [show d-1 = d-2+1 by omega,unitPrice,smallCost,largeCost,pow_succ]
  rw [show N^(d-2)*N*(8*N^(-1-ud)*(N^(-1+η))^(d-2)) =
    8*(N*N^(-1-ud))*(N*N^(-1+η))^(d-2) by rw [mul_pow]; ring]
  have f (a : ℝ) : N*N^a = N^(1+a) := by rw [Real.rpow_add p,Real.rpow_one]
  rw [f,f,←Real.rpow_mul_natCast p.le,mul_assoc,←Real.rpow_add p]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have q : ((d-2:ℕ):ℝ) ≤ 300 := by exact_mod_cast (show d-2 ≤ 300 by omega)
  apply Real.rpow_le_rpow_of_exponent_le h
  unfold ud η
  linarith

theorem count :
    ∀ᶠ N : ℕ in atTop, ∀ p : FanCandidate N → ℝ,
      (∀ a, p a ≤ unitPrice N a.walk.nEdge) →
        ∑ a, p a ≤ (N:ℝ)^(-η) := by
  classical
  filter_upwards [eventually_ge_atTop (1:ℕ),absorb (299*8) (show -ud/2 < -η by norm_num [ud,η])]
    with N hN cost p hp
  have l : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have np := zero_lt_one.trans_le l
  let cnt := fun d => ∑ a ∈ Finset.univ.filter (fun a : FanCandidate N => a.walk.nEdge = d), p a
  have hsum : (∑ a, p a) = ∑ d ∈ Finset.Icc 2 300, cnt d := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (g := fun a : FanCandidate N => a.walk.nEdge)
      (fun a _ => Finset.mem_Icc.mpr a.walk.hn) p
  rw [hsum]
  have v : ∀ d ∈ Finset.Icc 2 300, cnt d ≤ 8*(N:ℝ)^(-ud/2) := by
    intro d hd
    let L := Finset.univ.filter (fun a : FanCandidate N => a.walk.nEdge = d)
    calc
      cnt d ≤ (L.card:ℝ)*unitPrice N d := by
        rw [←nsmul_eq_mul,←Finset.sum_const]
        exact Finset.sum_le_sum fun a ha => by simpa only [(Finset.mem_filter.mp ha).2] using hp a
      _ ≤ (N:ℝ)^(d-1) * unitPrice N d :=
        mul_le_mul_of_nonneg_right (by
          exact_mod_cast (
            fan_candidate_card_at_length (N:=N) (Finset.mem_Icc.mp hd).2)) (unitPrice_nn np d)
      _ ≤ _ := length_sum l d hd
  refine (Finset.sum_le_sum v).trans (le_trans ?_ cost)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,←mul_assoc]
  norm_num

end
end CoulombR12.Fan
