import CoulombR12.RelativeDate.Span

/-! The reflected first gap and the propagated relative speed for an arbitrary pin and orientation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RelativeDate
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
open DatedForce (Visit Speed Screen delay delay_pos speed divide folded data)
variable {U L : ℝ}

open DatedForce (launch phases arrange)
open KeplerVolume (Sample clock)
open TreeVolume (pre)
variable {x : Sample} {o : Bool} {N : ℝ}

def Seen (P : Density T) (H : Force T) (o : Bool) (K : Set PhasePoint) (d q N : ℝ)
    (x : Sample) :=
  let z := data P H o x
  (-1:ℝ) ≤ x.2.1 ∧ |x.2.1| ≤ T ∧ H.cost ≤ scale N x.2 ∧
    z.1 ∈ K ∧ z.2 ∈ K ∧ ∃ t ∈ Icc 0 T, d ≤ |t - (|x.2.1|)| ∧ gap P H 0 z t ≤ q

def factor (P : Density T) := 1+2*growth P

lemma factor_pos (P : Density T) : 0 < factor P := by
  unfold factor; positivity [growth_pos P]

lemma reflect (z : ℝ) : |(|z|) - max z 0| = |min z 0| := by
  rcases le_total z 0 with a|a
  · rw [abs_of_nonpos a,max_eq_right a,sub_zero,abs_neg,min_eq_left a]
  simp [abs_of_nonneg a,max_eq_left a,min_eq_right a]

lemma seen (h : Seen P H o K d q N x)
    (rp : width N x.2 ≤ p) (lo : scale N x.2 ≤ Q) :
    (data P H o x,|x.2.1|) ∈ Test P H K d (factor P*p) q (2*growth P*Q) := by
  obtain ⟨l,y,v,r,s,t⟩ := h
  have a : max x.2.1 0 ∈ Icc 0 T := ⟨le_max_right ..,max_le
    ((le_abs_self _).trans y) ((abs_nonneg _).trans y)⟩
  have b := init P H o ((abs_nonneg _).trans y) ((le_abs_self _).trans y)
  let z := data P H o x
  have c : dist (H.go P 0 (max x.2.1 0) z.1) (P.move 0 (max x.2.1 0) z.2) ≤ scale N x.2 := by
    unfold z
    rw [b.1,b.2]
    exact phase _ _
  have u : Bounded P H z (2*growth P*scale N x.2) := by
    intro y hy
    rw [Force.zero_go]
    exact (le_max_right ..).trans (Returns.Chart.all_times v a c hy)
  have cp := mul_pos two_pos (growth_pos P)
  refine ⟨⟨r,s,⟨abs_nonneg _,y⟩,?_,t⟩,fun _ m =>
    (u _ m).trans (mul_le_mul_of_nonneg_left lo cp.le)⟩
  refine (gap_move P H 0 z a ⟨abs_nonneg _,y⟩ u).trans ?_
  change gap P H 0 (data P H o x) _ + _ ≤ _
  rw [reflect,mul_assoc _ (scale ..),mul_comm (scale ..),factor,add_mul,one_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((drift l).trans rp) cp.le)
  rw [gap,Force.zero_go,b.1,b.2,spatial]
  exact ((le_max_left ..).trans (le_max_right ..)).trans rp

end
end CoulombR12.RelativeDate
