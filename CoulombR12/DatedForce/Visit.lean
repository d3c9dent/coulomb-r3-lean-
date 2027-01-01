import CoulombR12.Returns.Visits

/-! Persist one of the two visits while leaving the first measuring time as an integration variable. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force Weights Threshold growth growth_pos growth_one Buffered)
open Returns.Chart (Twin gap gap_move record record_of_hit record_meas record_finite one_extra_dates)
attribute [local irreducible] Density.move Force.go
variable {a T D R r s t u q p Q M C d B τ c : ℝ}
    {n : ℕ} {P : Density T} {H G : Force T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {z : Twin} {F : FlowData a T}

def Visit (P : Density T) (H : Force T) (K : Set PhasePoint) (d p q : ℝ) :=
  {x : Twin × ℝ | x.1.1 ∈ K ∧ x.1.2 ∈ K ∧ x.2 ∈ Icc 0 T ∧ gap P H 0 x.1 x.2 ≤ p ∧
    ∃ t ∈ Icc 0 T, d ≤ |t-x.2| ∧ gap P H 0 x.1 t ≤ q}

def Speed (P : Density T) (H : Force T) (K : Set PhasePoint) (R : ℝ) :=
  ∀ z : Twin, z.1 ∈ K → z.2 ∈ K → ∀ t ∈ Icc 0 T,
    ‖(H.go P 0 t z.1).2‖ < R ∧ ‖(0:Force T).go P 0 t z.2‖ < R

def delay (d R : ℝ) := min (d/2) (1/(2*R))

lemma delay_pos (dp : 0 < d) (rp : 0 < R) : 0 < delay d R := by
  unfold delay;positivity

abbrev Screen (P : Density T) (H : Force T) (K : Set PhasePoint) (R d p q : ℝ) :=
  (fun x : (Twin × ℝ) × ℝ => (x.1.1,x.1.2,x.2)) ⁻¹'
    record P H 0 K R (d/2) (2*p) (2*q)

lemma holds (v : Speed P H K R) (rp : 0 < R) (dp : 0 < d)
    (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1) (e : (z,s) ∈ Visit P H K d p q) :
    ∃ a b, delay d R*q ≤ b-a ∧ Icc a b ⊆ Prod.mk (z,s) ⁻¹' Screen P H K R d p q := by
  obtain ⟨m,l,hs,hp,t,ht,g,y⟩ := e
  have u : delay d R*q ≤ d/2 :=
    (mul_le_of_le_one_right (delay_pos dp rp).le qu).trans (min_le_left ..)
  obtain ⟨a,b,ha,hb,h,j⟩ := Returns.inward_interval hs ht g u
  refine ⟨a,b,h,fun x hx => ?_⟩
  have ix := Icc_subset_Icc ha hb hx
  have b := v z m l _ hs
  refine record_of_hit P H 0 z m l hs ix (j _ hx).1 b.1 b.2 (hp.trans_lt (by linarith)) ?_
  have vel (r) (hr : r ∈ Icc 0 T) :
      dist (H.go P 0 r z.1).2 ((0:Force T).go P 0 r z.2).2 ≤ 2*R := by
    have a := v z m l _ hr
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add a.1.le ((norm_snd_le _).trans a.2.le))
  have h₁ := gap_move P H 0 z ht ix vel
  have z₁ : 2*R * (delay d R*q) ≤ q := by
    rw [←mul_assoc]
    exact mul_le_of_le_one_left qp.le ((mul_le_mul_of_nonneg_left (min_le_right ..)
      (by positivity : 0 ≤ 2*R)).trans_eq (mul_one_div_cancel (by positivity)))
  linarith only [h₁,y,(mul_le_mul_of_nonneg_left (j _ hx).2 (by positivity : 0 ≤ 2*R)).trans z₁]

end
end CoulombR12.DatedForce
