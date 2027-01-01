import CoulombR12.PhysicalClamp.Agreement

/-! The actual positive-time comparison acceleration. Negative measurement times create no additional impulse. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open ClampedField
variable (R : Scale) (h : R.small ≤ 1/4)
    {y v : R3} {σ : ℝ}

open RetainedForce

def B (K : KeplerSolution) (s t : ℝ) :=
  R.B K.hT (K.z s) h s t (K.v s)

lemma B_int (K : KeplerSolution) (s : ℝ) :
    IntegrableOn (B R h K s) (Icc 0 K.T) := by
  have k : B R h K s = (Ioi 0).indicator (field R h K s) := by
    funext t
    by_cases g : 0 < t
    · simp only [B,Scale.B,field,ite_eq_left g,indicator_of_mem (mem_Ioi.mpr g)]
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from g),B,Scale.B,ite_eq_right g]
      rfl
  rw [k]
  exact ((ca R h K s).continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ioi

lemma positive (ht : 0 < t) : B R h K s t = field R h K s t := by
  rw [B,Scale.B,ite_eq_left ht];rfl

lemma past (ht : t ≤ 0) : B R h K s t = 0 := by
  rw [B,Scale.B,ite_eq_right (not_lt.mpr ht)];rfl

lemma size (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    ‖B R h K s t‖ ≤ R.major * weight s R.p R.q t := by
  rcases eq_or_lt_of_le ht.1 with e|e
  · rw [past R h e.symm.le,norm_zero]
    exact mul_nonneg R.maj_pos.le (by unfold weight; positivity [R.hp,R.hq])
  rw [positive R h e,matched R h hs ht]
  exact R.sized (abs_nonneg _) _

lemma far (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) (hp : 0 < H) (f : H ≤ |t-s|) :
    ‖B R h K s t‖ ≤ R.major * 4 * weight s (R.q*H) R.q t := by
  have qp := R.hq
  have pp := R.hp
  refine (size R h hs ht).trans ?_
  rw [mul_assoc,weight,weight]
  apply mul_le_mul_of_nonneg_left _ R.maj_pos.le
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_one]
  have b : R.q*H+R.q*|t-s| ≤ 2*(R.p+R.q*|t-s|) := by
    linarith [mul_le_mul_of_nonneg_left f qp.le]
  exact (pow_le_pow_left₀ (by positivity) b 2).trans_eq (by ring)

lemma exterior {S : Set ℝ} (hs : s ∈ Icc 0 K.T) (hp : 0 < H)
    (ms : MeasurableSet S) (sub : S ⊆ Icc 0 K.T) (u : ∀ t ∈ S, H ≤ |t-s|) :
    (∫ t in S, ‖B R h K s t‖) ≤ 32/(R.n*R.c^2*R.q^2*H) := by
  refine (integrate hs (mul_pos R.hq hp) R.hq ((B_int R h K s).mono_set sub).norm ms sub
    (mul_nonneg R.maj_pos.le (by norm_num : (0:ℝ) ≤ 4))
    (fun t ht => far R h hs (sub ht) hp (u t ht))).trans_eq ?_
  unfold Scale.major
  ring

end
end CoulombR12.PhysicalClamp
