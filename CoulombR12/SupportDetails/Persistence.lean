import CoulombR12.ElasticRank.Volume
import CoulombR12.AmbientDetails.Elastic

/-! Persistence on the entire set of eligible seeds in a fixed closed neighbourhood. There is no low-weight or sample-size filter. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SupportDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Returns
open ElasticRank (pack)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3} {K : Set PhasePoint} {A : Seed}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

def visits (P : Density T) (K : Set PhasePoint) (R d p : ℝ) : Set Seed :=
  {A | ∃ t : ℝ, pack (observe A t) ∈ ElasticRank.trial P K R d p}

theorem persistence (P : Density T) (tn : 0 ≤ T) (m : IsClosed K)
    (hr : 0 < R) (hd : 0 < d) (hp : 0 < p) (hu : p ≤ 1) :
    duration P R d * p * (seeds T R).real (visits P K R d p) ≤
      (tests T R (d/2)).real (pack ⁻¹' ElasticRank.trial P K R (d/2) (2*p)) := by
  have meas := ElasticRank.pack_volume.measurable
    (ElasticRank.trial_compact P m R (d/2) (2*p)).measurableSet
  have g := duration_pos P tn hr hd
  have l := (mul_le_of_le_one_right g.le hu).trans (min_le_left ..)
  apply duration_bound meas (mul_nonneg g.le hp.le)
  rintro A ⟨t,⟨⟨⟨ha,hx,j⟩,ok⟩,lag⟩,hit₀⟩
  change A.1.1 ∈ Icc 0 T at ha
  change t ∈ Icc 0 T at j
  change d ≤ |t-A.1.1| at lag
  have speeds : max ‖A.2.1‖ ‖A.2.2‖ ≤ R := mem_closedBall_zero_iff.mp hx.2
  obtain ⟨hv,hw⟩ := max_le_iff.mp speeds
  have stop : observe A t ∈ hit P p := by
    change dist (pos P (A.1,t) A.2.1) (pos P (A.1,t) A.2.2) ≤ p
    rw [dist_eq_norm];exact hit₀
  obtain ⟨r,s,a,b,q,i⟩ := inward_interval ha j lag l
  refine ⟨r,s,a,b,q,?_⟩
  intro u h
  have h₀ := Icc_subset_Icc a b h
  obtain ⟨delay,close⟩ := i u h
  refine ⟨delay,⟨⟨⟨ha,hx,h₀⟩,?_⟩,delay⟩,?_⟩
  · rcases ok with left|⟨time,z,zone,valid⟩
    · exact Or.inl left
    change A.1.1 ≤ t at time
    have ahead : d ≤ t - A.1.1 := by rwa [abs_of_nonneg (sub_nonneg.mpr time)] at lag
    exact Or.inr ⟨show A.1.1 ≤ u by linarith [neg_le_abs (u-t)],z,zone,valid⟩
  change ‖pos P (A.1,u) A.2.1 - pos P (A.1,u) A.2.2‖ ≤ 2*p
  rw [←dist_eq_norm]
  apply persist P ha j h₀ hv hw stop
  have := P.m_nonneg
  have f : 0 ≤ 2*(R+P.M*T) := by positivity
  have t₀ := (le_div_iff₀ (by positivity : 0 < 1+2*(R+P.M*T))).mp
    (show duration P R d ≤ 1/(1+2*(R+P.M*T)) from min_le_right ..)
  have e : 2*(R+P.M*T) * duration P R d ≤ 1 := by linarith
  apply (mul_le_mul_of_nonneg_left close f).trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left hp.le e

end
end CoulombR12.SupportDetails
