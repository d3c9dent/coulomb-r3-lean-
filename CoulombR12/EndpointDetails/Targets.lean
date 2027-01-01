import CoulombR12.EndpointDetails.Singular

/-! A single target bound including both full-length time orders. At zero deficit the bound is linear. The subsequent integral uses the exact unweighted domain of (W). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.EndpointDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Returns
open DirichletDetails (c)
open AmbientDetails (B)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

def target (Q : Tower.First T) (a b R p : ℝ) (x y : R3) : Set R3 :=
  {w | ‖w‖ ≤ R ∧ dist y (X Q a b x w) ≤ p}

def price (p Δ : ℝ) := if 0 < Δ then min p (p^3/Δ^2) else p

theorem measurable (e : P.f = Q.f) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (R p : ℝ) (x y : R3) : MeasurableSet (target Q a b R p x y) := by
  have cont : Continuous (X Q a b x) := by
    rw [X_eq e ha hb]
    exact (Variation.lipschitz P ha hb x).continuous
  exact ((isClosed_le continuous_id.norm (continuous_const (y:=R))).inter
    (isClosed_le (continuous_const.dist cont) continuous_const)).measurableSet

theorem volume_bound (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 ≤ c Q)
    (hr : 0 < R) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
      ∀ x y : R3, ‖x‖ ≤ R → ∀ p : ℝ, 0 < p →
        volume.real (target Q a b R p x y) ≤ C * price p (T-|b-a|) := by
  obtain ⟨C,cn,slice⟩ := Endpoint.sliced (nonneg tn e q) tn R hd
  refine ⟨8*C*max (R^2) ((Variation.constantD P d)^2),by positivity,?_⟩
  intro a ha b hb lag x y hx p pp
  let H := target Q a b R p x y
  have m : MeasurableSet H := measurable e ha hb R p x y
  have test : ∀ w ∈ H, ‖w‖ ≤ R ∧ dist y (Variation.X P a b x w) ≤ p := by
    rw [←X_eq e ha hb]
    exact fun _ hw => hw
  unfold price
  split_ifs with h
  · exact slice.target cn (nonneg tn e q) hr hd ha hb lag hx m test pp h le_rfl
  apply (slice.chord cn ha hb lag hx m test pp (show 0 < 2*R by positivity) ?_).trans
  · exact le_trans (le_of_eq (by ring : C*(2*R)^2*(2*p) = 8*C*R^2*p))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..)
        (by positivity)) pp.le)
  intro v hv w hw
  rw [dist_eq_norm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (test v hv).1 (test w hw).1)

theorem average (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 ≤ c Q)
    (hr : 0 < R) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      integralW T (phase Q) (fun _ => 1) R d 1 p ≤ C * (p^3*(1+|Real.log p|)) := by
  obtain ⟨C,cn,h⟩ := Endpoint.average (nonneg tn e q) tn hr hd
  refine ⟨C,cn,fun p hp => ?_⟩
  change integralW T (phase Q) unitWeights.Γ R d 1 p ≤ _
  rw [integral_eq Q P e,←weighted_eq P unitWeights zero_le_one,unit_weighted]
  exact h p hp

end
end CoulombR12.EndpointDetails
