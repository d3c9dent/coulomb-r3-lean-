import CoulombR12.MixedDetails.Observed
import CoulombR12.MixedDetails.Limit

/-! Uniform little-o of N⁻χᐟ⁵ on the entire common prefix for either ordering of the two nonisolated cases. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' A B D d x y z : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

variable {k : ℕ} {P P' : GroupSystem k} {T Tbar : ℝ}

theorem both_weak (e : LocalEdge P) (f : LocalEdge P') (h0 : P.t₀ = 0)
    (h0' : P'.t₀ = 0) (eq : P'.N = P.N) (hn : 1 ≤ P.N) (st : P.t₁ ≤ 1)
    (bp : 0 < Tbar) (kp : 0 ≤ K) (p₀ : LocalTestParams)
    (w : (e.dStar Tbar).real univ ≤ P.N^(-p₀.a/2))
    (g : (f.dStar Tbar).real univ ≤ P'.N^(-p₀.a/2)) :
    Marks.moment K e f ≤ 2*K*P.N^(-p₀.a/2) := by
  let J := Icc 0 (min P.t₁ P'.t₁)
  have l : J ⊆ Icc 0 P.t₁ := Icc_subset_Icc_right (min_le_left ..)
  have m : J ⊆ Icc 0 P'.t₁ := Icc_subset_Icc_right (min_le_right ..)
  have a := (mass_mono e h0 l).trans ((mass_weak e h0 bp).trans w)
  have b := (mass_mono f h0' m).trans ((mass_weak f h0' bp).trans g)
  rw [eq] at b
  have j := regular e h0 le_rfl
  have i := regular f h0' le_rfl
  have d (t : ℝ) (ht : t ∈ J) : |t-0| ≤ 1 := by
    rw [sub_zero,abs_of_nonneg (l ht).1]
    exact (l ht).2.trans st
  refine ((Mixed.centred P.hN kp j i measurableSet_Icc l m 0).trans
    (centred hn kp j i measurableSet_Icc l m zero_lt_one le_rfl
      (by simpa only [one_mul] using a : mass P.N (Repeat.radius e) J ≤ 1*P.N^(-p₀.a/2))
      (by simpa only [one_mul] using b) zero_le_one d)).trans_eq ?_
  rw [show -p₀.a/2/3 + 2*(-p₀.a/2)/3 = -p₀.a/2 by ring]
  ring

def QuietBounds (p : LocalTestParams) (T Tbar A : ℝ) (e : LocalEdge P) :=
  (e.dStar Tbar).real univ ≤ P.N^(-p.a/2) ∨
    ((e.omega T Tbar A).real univ ≤ P.N^(4*p.sigma) ∧
     e.outsideMass T Tbar A ≤ P.N^(-(1/1000:ℝ)))

theorem either (p₀ : LocalTestParams) (tp : 0 < T) (t1 : T ≤ 1)
    (bp : 0 < Tbar) (b1 : Tbar ≤ 1) (ap : 0 < A) (kp : 0 ≤ K) (zp : 0 < z) :
    ∀ᶠ n : ℝ in atTop, ∀ {k : ℕ} {P P' : GroupSystem k} (e : LocalEdge P) (f : LocalEdge P'),
      P.t₀ = 0 → P'.t₀ = 0 → P.N = n → P'.N = n → P.t₁ ≤ T → P'.t₁ ≤ T →
      QuietBounds p₀ T Tbar A e → QuietBounds p₀ T Tbar A f →
      Marks.moment K e f < z * n^(-p₀.chi/5) := by
  have d : -p₀.a/2 < -p₀.chi/5 := by linarith [p₀.twelve_chi_le_five_a,p₀.a_pos]
  filter_upwards [eventually_ge_atTop (3:ℝ),recent_small p₀ K (1+A) zp,dominated (2*K) d zp]
    with n hn h u k P P' e f h0 h0' eq eq' st st' a b
  subst n
  have g : (f.dStar Tbar).real univ ≤ P'.N^(-p₀.a/2) ∨
      (f.omega T Tbar A).real univ ≤ P'.N^(4*p₀.sigma) := b.imp_right And.left
  rcases a with a|a
  · rcases b with b|b
    · refine (both_weak e f h0 h0' eq' (by linarith) (st.trans t1) bp kp p₀ a b).trans_lt
        (lt_of_le_of_lt ?_ u)
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_lt_log_of_three_le hn).le) (Real.rpow_nonneg P.hN.le _)
    · have r : Marks.moment K e f = Marks.moment K f e := by
        rw [Marks.moment,Marks.moment,eq',min_comm,Repeat.symm]
      rw [r,←eq']
      rw [←eq'] at hn h
      exact (observed f e h0' h0 eq'.symm hn st' tp t1 bp b1 ap kp p₀ b.1 b.2 (.inl a)).trans_lt h
  · exact (observed e f h0 h0' eq' hn st tp t1 bp b1 ap kp p₀ a.1 a.2 g).trans_lt h

end
end CoulombR12.MixedDetails
