import CoulombR12.Passages.Profile

/-! Consistency with the physical coordinates. Initial-speed
normalization is performed once for the whole stopped history. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : Profile P i j)


def withInitialSpeed : Profile P i j := by
  have hzero : (0 : ℝ) ∈ Icc 0 P.t₁ := left_mem_Icc.mpr F.law.time
  have hQ := F.hQ
  have hCq : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have hC := F.hC
  have hc := F.hc
  have hq0 := P.qScale_pos_of_r_pos (F.hsep 0 hzero)
  obtain ⟨hql, hqu⟩ := F.hq 0 hzero
  have hh : P.qScale i j 0 / F.Cq ≤ F.Q :=
    (div_le_iff₀ hCq).2 (mul_comm F.Q F.Cq ▸ hqu)
  have hh' : F.Q ≤ F.Cq * P.qScale i j 0 :=
    ((div_le_iff₀ hCq).1 hql).trans_eq (mul_comm ..)
  refine ⟨P.qScale i j 0,F.c / F.Cq,F.C * F.Cq,F.Cq ^ 2,F.stop,F.lag,
    ⟨⟨P.hN,hq0,F.law.time,F.r_cont,F.hsep⟩,F.law.st,F.law.lp,by positivity,
      (div_le_one hCq).mpr (F.law.cu.trans F.hCq),?_⟩,min_le_left ..,by positivity,
    one_le_pow₀ F.hCq,F.h0,F.hsim,?_,?_,?_⟩
  · intro u hu t ht l y
    have h₁ : P.r i j u / F.Cq ≤ P.r i j u :=
      (div_le_iff₀ hCq).2 (le_mul_of_one_le_right (F.hsep _ hu).le F.hCq)
    refine le_trans ?_ (F.law.low u hu t ht l y)
    rw [show (F.c / F.Cq) * (P.r i j u + P.qScale i j 0 * |t-u|) =
      F.c * (P.r i j u / F.Cq + (P.qScale i j 0 / F.Cq) * |t-u|) by ring]
    exact mul_le_mul_of_nonneg_left
      (add_le_add h₁ (mul_le_mul_of_nonneg_right hh (abs_nonneg _))) hc.le
  · intro u hu t ht
    have h₂ : P.r i j u ≤ F.Cq * P.r i j u := le_mul_of_one_le_left (F.hsep _ hu).le F.hCq
    refine (F.spread u hu t ht).trans ?_
    exact (mul_le_mul_of_nonneg_left
      (add_le_add h₂ (mul_le_mul_of_nonneg_right hh' (abs_nonneg _))) hC.le).trans_eq (by ring)
  · intro t ht
    obtain ⟨hl, hu⟩ := F.hq t ht
    refine ⟨?_, ?_⟩
    · refine (show P.qScale i j 0 / F.Cq ^ 2 ≤ F.Q / F.Cq from ?_).trans hl
      apply (div_le_iff₀ (sq_pos_of_pos hCq)).2
      convert hqu using 1
      field_simp
    · refine hu.trans ?_
      have h := mul_le_mul_of_nonneg_left hql (sq_nonneg F.Cq)
      convert h using 1
      field_simp
  · intro u hu t ht l y
    have h₁ : P.r i j u / F.Cq ≤ P.r i j u :=
      (div_le_iff₀ hCq).2 (le_mul_of_one_le_right (F.hsep _ hu).le F.hCq)
    refine le_trans ?_ (F.wide u hu t ht l y)
    rw [show (F.c / F.Cq) * (P.r i j u + P.qScale i j 0 * |t-u|) =
      F.c * (P.r i j u / F.Cq + (P.qScale i j 0 / F.Cq) * |t-u|) by ring]
    exact mul_le_mul_of_nonneg_left
      (add_le_add h₁ (mul_le_mul_of_nonneg_right hh (abs_nonneg _))) hc.le

theorem initial_theta {A : ℝ} (h : pulseTheta P.N F.p F.Q ≤ A) :
    pulseTheta P.N F.withInitialSpeed.p F.withInitialSpeed.Q ≤ A * F.Cq ^ 2 := by
  have b : 0 < F.Cq := zero_lt_one.trans_le F.hCq
  have l := (F.hq 0 (left_mem_Icc.mpr F.law.time)).1
  have hp := mul_pos P.hN F.p_pos
  have hq := div_pos F.hQ b
  change pulseTheta P.N F.p (P.qScale i j 0) ≤ _
  unfold pulseTheta at h ⊢
  simp only [one_div] at h ⊢
  refine (inv_anti₀ (mul_pos hp (sq_pos_of_pos hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le l 2) hp.le)).trans ?_
  convert mul_le_mul_of_nonneg_right h (sq_nonneg F.Cq) using 1
  field_simp [P.hN.ne', F.p_pos.ne', F.hQ.ne', b.ne']

end Profile

namespace Condition
variable {k : ℕ} {S : GroupSystem k} {i j : Fin k} {T : ℝ} {P : IsolatedPair} {B : Bounds}

def profile (h : Condition B P) (tp : 0 < T) (st : P.s ≤ T)
    (hs : P.s = S.t₁) (hN : P.N = S.N) (h0 : S.t₀ = 0) (hsim : S.sim i j)
    (hr : P.r = S.r i j) (hq : P.phaseScale = S.qScale i j) : Profile S i j := by
  have e := cell_spec tp B.dn
  refine ⟨P.Q,B.c,B.hi,B.speedFactor,T,cell T B.D,?_,h.qle,
    zero_lt_one.trans_le B.high,B.one,h0,hsim,?_,?_,?_⟩
  · rw [← hN,← hs,← hr]
    exact ⟨⟨P.hN,P.hQ,P.hs,P.r_cont,fun _ ht => P.r_pos ht⟩,st,e.1,B.low,B.le,
      fun _ ha _ hb l r => h.radial ha hb (by linarith [e.1,e.2.2]) r⟩
  · rw [← hs,← hr]
    exact fun _ hu _ ht => h.upper hu ht
  · rw [← hs,← hq]
    exact h.phase
  · rw [← hs,← hr]
    exact fun _ ha _ hb l r => h.radial ha hb (l.trans e.2.2) r

end Condition
end Passages
end
end CoulombR12
