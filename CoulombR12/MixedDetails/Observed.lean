import CoulombR12.MixedDetails.Centred
import CoulombR12.DensityDetails.Outside
import CoulombR12.Marks.Transfer

/-! Choose an actual minimizing time for the first physical measure. The second may satisfy either of the two nonisolated criteria and have a different prefix length. -/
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

lemma envelope (e : LocalEdge P) (h0 : P.t₀ = 0)
    (hn : 3 ≤ P.N) (tp : 0 < T) (bp : 0 < Tbar) (ap : 0 < A)
    (p₀ : LocalTestParams)
    (g : (e.dStar Tbar).real univ ≤ P.N^(-p₀.a/2) ∨
         (e.omega T Tbar A).real univ ≤ P.N^(4*p₀.sigma))
    {E : Set ℝ} (l : E ⊆ Icc 0 P.t₁) :
    mass P.N (Repeat.radius e) E ≤ (1+A)*Real.log P.N*P.N^(4*p₀.sigma) := by
  have lp := one_lt_log_of_three_le hn
  have h : 1 ≤ P.N := by linarith
  rcases g with g|g
  · have w := (mass_mono e h0 l).trans ((mass_weak e h0 bp).trans g)
    refine w.trans (le_trans (Real.rpow_le_one_of_one_le_of_nonpos h
      (by linarith [p₀.a_pos])) ?_)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) lp.le)
      (Real.one_le_rpow h (by linarith [p₀.sigma_pos]))
  · refine (mass_weight e h0 ap tp hn (Tbar:=Tbar) MeasurableSet.univ l
      (subset_univ _)).trans ?_
    have logp := zero_lt_one.trans lp
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) logp.le) g
      measureReal_nonneg (by positivity)

theorem observed (e : LocalEdge P) (f : LocalEdge P') (h0 : P.t₀ = 0)
    (h0' : P'.t₀ = 0) (eq : P'.N = P.N) (hn : 3 ≤ P.N) (st : P.t₁ ≤ T)
    (tp : 0 < T) (t1 : T ≤ 1) (bp : 0 < Tbar) (b1 : Tbar ≤ 1) (ap : 0 < A)
    (kp : 0 ≤ K) (p₀ : LocalTestParams)
    (w : (e.omega T Tbar A).real univ ≤ P.N^(4*p₀.sigma))
    (o : e.outsideMass T Tbar A ≤ P.N^(-(1/1000:ℝ)))
    (g : (f.dStar Tbar).real univ ≤ P'.N^(-p₀.a/2) ∨
         (f.omega T Tbar A).real univ ≤ P'.N^(4*p₀.sigma)) :
    Marks.moment K e f ≤
      2*K*((1+A)*Real.log P.N)*P.N^(-(3/100:ℝ)+4*p₀.sigma) +
      4*K*((1+A)*Real.log P.N)*P.N^(-(1/3000:ℝ)+8*p₀.sigma/3) := by
  let J := Icc 0 (min P.t₁ P'.t₁)
  have l : J ⊆ Icc 0 P.t₁ := Icc_subset_Icc_right (min_le_left ..)
  have m : J ⊆ Icc 0 P'.t₁ := Icc_subset_Icc_right (min_le_right ..)
  have lp := log_pos_of_three_le hn
  obtain ⟨τ,hτ,h⟩ := (DensityDetails.attained e h0 hn tp bp A).2
  let E := {t | P.N^(-(3/100:ℝ)) < |t-τ|}
  have a := mass_weight e h0 ap tp hn (Tbar:=Tbar) (E:=E) (B:=J ∩ E)
    (measurableSet_lt measurable_const (by fun_prop))
    (inter_subset_left.trans l) inter_subset_right
  have small : mass P.N (Repeat.radius e) (J ∩ E) ≤
      (1+A)*Real.log P.N*P.N^(-(1/1000:ℝ)) := by
    refine a.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) lp.le)
      (h.ge.trans o) measureReal_nonneg (by positivity)
  have near (t) (ht : t ∈ J) : |t-τ| ≤ 2 :=
    abs_le.mpr ⟨by linarith [(l ht).1,hτ.2],by linarith [(l ht).2,hτ.1]⟩
  refine (two_regions p₀ (by linarith : 1 ≤ P.N) kp (regular e h0 le_rfl)
    (regular f h0' le_rfl) measurableSet_Icc l m (by positivity : 0 < (1+A)*Real.log P.N)
    (fun _ _ sub => envelope e h0 hn tp bp ap p₀ (.inr w) (sub.trans l))
    ?_ near small).2.2
  intro E _ sub
  rw [←eq]
  exact envelope f h0' (eq.symm ▸ hn) tp bp ap p₀ g (sub.trans m)

end
end CoulombR12.MixedDetails
