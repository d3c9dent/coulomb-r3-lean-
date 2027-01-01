import CoulombR12.CycleDensity.Bridge
import CoulombR3.Section3.SpreadAtom

/-! A dyadic majorant with the same drift inequality as the signed observation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume
open Spread (Sample Limited tall fee atom PairBin px qx Bin bin)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {N T a s t c A R H p q u v C d : ℝ}
  {z : PhasePoint} {j : RoughPin} {ρ : RoughPin → ℝ≥0∞} {w : ℝ≥0∞}

def posScale (C : ℝ) (b : PairBin N) := 2*C*px b
def velScale (C : ℝ) (b : PairBin N) := C*qx b
def maxScale (C R : ℝ) := 2*C*tall R
def weight (C H : ℝ) := 8*C^4*H

structure BinFits (N R C : ℝ) (b : PairBin N) : Prop where
  low : N^(-3:ℝ) ≤ posScale C b
  high : posScale C b ≤ maxScale C R
  pos : 0 < posScale C b
  vel : 0 < velScale C b
  cap : velScale C b ≤ maxScale C R

lemma to_bin_floor (h : Window N R H p q j w) (hn : 1 ≤ N) (r : 1 ≤ R) (s : 0 ≤ H)
    (u : 2*(R+4) ≤ C) :
    ∃ b : PairBin N, BinFits N R C b ∧ p ≤ posScale C b ∧ trueTime (posScale C b) (velScale C b) j.1 ∧
      w ≤ ENNReal.ofReal (weight C H) *
        atom 1 (posScale C b) (velScale C b) j.2 := by
  obtain ⟨i,il,ih⟩ := Spread.locate hn h.pos
  obtain ⟨k,kl,kh⟩ := Spread.locate hn h.vel
  have np := zero_lt_one.trans_le hn
  have cp : 0 < C := by linarith
  have ip := Spread.bin_pos np i
  have kp := Spread.bin_pos np k
  have pp := ip.trans_le il
  have qp := kp.trans_le kl
  have m : N^(-3:ℝ) ≤ bin N i := by
    unfold bin
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have ip' := il.trans h.pmax
  have kp' := kl.trans h.qmax
  let b := (i,k)
  have d : posScale C b = 2*C*bin N i := rfl
  have e : velScale C b = C*bin N k := rfl
  have a : 0 < posScale C b := by rw [d];positivity
  have l : 0 < velScale C b := by rw [e];positivity
  refine ⟨b,⟨?_,?_,a,l,?_⟩,?_,?_,?_⟩
  · rw [d]
    exact m.trans (le_mul_of_one_le_left ip.le (by linarith))
  · rw [d,maxScale];gcongr
  · rw [e,maxScale];gcongr;linarith
  · rw [d]
    exact ih.trans (by gcongr; linarith)
  · intro f
    rw [d,e,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left
      (((mul_le_mul_of_nonneg_left kl (abs_nonneg _)).trans (h.drift f)).trans ih) cp.le).trans_eq
        (by ring)
  have g (x y : ℝ) (e : x ≤ 2*y) (z : 0 < y) : (R+4)*x ≤ C*y :=
    (mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ R+4)).trans (by
      rw [←mul_assoc,mul_comm (R+4) 2]; exact mul_le_mul_of_nonneg_right u z.le)
  obtain ⟨y,v⟩ := Lag.box_mem.mp h.box
  have b₀ : j.2 ∈ Lag.box (1*posScale C b) (1*velScale C b) := by
    rw [one_mul,one_mul,d,e,Lag.box_mem]
    exact ⟨(y.trans (g _ _ ih ip)).trans (by nlinarith),v.trans (g _ _ kh kp)⟩
  refine h.bound.trans ?_
  rw [atom,indicator_of_mem b₀,← ENNReal.ofReal_mul (by unfold weight;positivity),←div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  rw [weight,d,e]
  calc
    _ ≤ H / (bin N i^3 * bin N k) := by gcongr
    _ = _ := by field_simp;norm_num

lemma to_bin (h : Window N R H p q j w) (hn : 1 ≤ N) (r : 1 ≤ R) (s : 0 ≤ H)
    (u : 2*(R+4) ≤ C) :
    ∃ b : PairBin N, BinFits N R C b ∧ trueTime (posScale C b) (velScale C b) j.1 ∧
      w ≤ ENNReal.ofReal (weight C H) *
        atom 1 (posScale C b) (velScale C b) j.2 := by
  obtain ⟨b,f,_,t,l⟩ := to_bin_floor h hn r s u
  exact ⟨b,f,t,l⟩

end
end CoulombR12.CycleDensity
