import CoulombR12.Marks.Initial
import CoulombR3.Section3.WordsBlocks

/-! A marked edge carries the same mass in *each* of the original
ATG stamps, even when the physical prefix ends in an earlier stamp. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
open CoulombR3.Section3

def uniform (T W : ℝ) : Measure ℝ :=
  ENNReal.ofReal (W/T) • volume.restrict (Icc (0:ℝ) T)

def bin (T : ℝ) (h : 3 ≤ N) (i : Fin (blockCount N)) := wordBin T h ⁻¹' {i}

theorem bin_meas (p : 0 < T) (h : 3 ≤ N) (i : Fin (blockCount N)) :
    MeasurableSet (bin T h i) :=
  (bin_law p h).1 (measurableSet_singleton i)

theorem uniform_apply (p : 0 < T) (q : 0 ≤ W) (E : Set ℝ) :
    (uniform T W).real E = W/T * volume.real (E ∩ Icc 0 T) := by
  rw [uniform,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (div_nonneg q p.le),
    measureReal_restrict_apply' measurableSet_Icc]

theorem uniform_total (p : 0 < T) (q : 0 ≤ W) :
    (uniform T W).real univ = W := by
  rw [uniform_apply p q,univ_inter,Real.volume_real_Icc,sub_zero,
    max_eq_left p.le,div_mul_cancel₀ W p.ne']

theorem bin_length (p : 0 < T) (h : 3 ≤ N) (i : Fin (blockCount N)) :
    volume.real (bin T h i ∩ Icc 0 T) = blockLen T N := by
  let l := blockLen T N
  have lp : 0 < l := blockLen_pos p h
  have h0 : 0 ≤ (i.val:ℝ)*l := by positivity
  have h1 : ((i.val:ℝ)+1)*l ≤ T := by
    refine le_trans ?_ (blockCount_mul_blockLen h).le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) lp.le
  have g : (i.val:ℝ)*l ≤ (i.val+1:ℝ)*l := by linarith
  have lo : Ico ((i.val:ℝ)*l) ((i.val+1:ℝ)*l) ⊆ bin T h i ∩ Icc 0 T := by
    rintro x ⟨a,b⟩
    refine ⟨?_,h0.trans a,b.le.trans h1⟩
    change wordBin T h x = i
    have eq : ⌊x/l⌋₊ = i.val := Nat.floor_eq_iff (div_nonneg (h0.trans a) lp.le) |>.mpr
      ⟨(le_div_iff₀ lp).mpr a,(div_lt_iff₀ lp).mpr b⟩
    exact Fin.ext (show min ⌊x/l⌋₊ (blockCount N-1) = i.val by
      rw [eq,min_eq_left (by omega : i.val ≤ blockCount N-1)])
  have hi : bin T h i ∩ Icc 0 T ⊆ Icc ((i.val:ℝ)*l) ((i.val+1:ℝ)*l) := by
    intro x hx
    have c := ((bin_law p h).2.2 T le_rfl i ⟨hx.2,hx.1⟩).1
    simpa only [blockSet,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using c
  have a := measureReal_mono lo (μ:=volume) (measure_ne_top_of_subset hi (by finiteness))
  have b := measureReal_mono hi (μ:=volume)
  rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr g)] at a
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr g)] at b
  change _ = l
  linarith

theorem uniform_stamp (p : 0 < T) (q : 0 ≤ W) (h : 3 ≤ N) (i : Fin (blockCount N)) :
    (uniform T W).real (bin T h i) = W / (blockCount N:ℝ) := by
  rw [uniform_apply p q,bin_length p h,blockLen]
  have j := blockCount_pos h
  field_simp

end Passages.Graph
end
end CoulombR12
