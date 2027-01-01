import CoulombR12.Scales.Steps

/-! Successive lists at the R12 transfer exponent. The cell count z is fixed before the first level. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Scales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section3.Pins
open CoulombR3.Section3.Pins.Powers (fine wide fine_bounds wide_pos)
variable {r : Coordinates.Range} {ε v x : ℝ} {i g j z : ℕ}
attribute [local irreducible] Coordinates.Range.g
  Coordinates.Range.R Sync.size

lemma at_most (r : Coordinates.Range) (i : ℕ) : levels r i ≤ r.p.nu :=
  (mono r).antitone (Nat.zero_le i)

lemma unit (r : Coordinates.Range) : r.p.nu ≤ 1 := by
  have h := r.p.hlam_lt
  norm_num at h
  linarith [r.p.hnu_lt]

lemma narrow (r : Coordinates.Range) (i : ℕ) : StrictAnti (lo r i) := by
  refine strictAnti_nat_of_succ_lt fun j => ?_
  have e : hi r i (j+1) = lo r i j / 100000 := rfl
  linarith [(bounds r i (j+1)).2.1,(bounds r i j).1]

theorem coordpowers (t : Tiny r ε) (h : i ≤ r.g) (a : ((z:ℝ)+1)*r.p.nu ≤ 1)
    (b : j < r.J) :
    10^7*((z:ℝ)+1)*((r.g:ℝ)+1)*(ε+levels r (i+1)) < lo r i j/1000 := by
  have e : ε ≤ levels r (i+1) := t.2.1.trans ((mono r).antitone (Nat.succ_le_succ h))
  have f : ((z:ℝ)+1)*levels r i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (at_most r i) (by positivity)).trans a
  have c : 10^12*((r.g:ℝ)+1)*levels r (i+1) ≤ lo r i (r.J-1)*levels r i :=
    (step_bounds r (pos r i)).2.2
  have d : lo r i (r.J-1) ≤ lo r i j := (narrow r i).antitone (by omega)
  have k := (bounds r i (r.J-1)).1
  linarith only [k,d,mul_le_mul_of_nonneg_left c (show 0 ≤ (z:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left f k.le,
    mul_le_mul_of_nonneg_left e (show 0 ≤ ((z:ℝ)+1)*((r.g:ℝ)+1) by positivity)]

def list (t : Tiny r ε) (i : ℕ) (h : i ≤ r.g) : CoordPowers r.J where
  G := r.g
  ν := levels r i
  ν' := levels r (i+1)
  ε := ε
  a j := lo r i j
  b j := hi r i j
  hν_pos := pos r _
  hν_lt := mono r (Nat.lt_succ_self i)
  hε_pos := t.1
  ha_pos j := (bounds r i j).1
  hb_pos j := wide_pos r.ha (shrink_pos r (pos r i)) r.g j
  hb1 _ := by
    change shrink r (levels r i) / 10^8 < _
    linarith [pos r i,shrink_le r (pos r i)]
  hb_step j _ := by
    change lo r i j / 100000 < lo r i j / 10000
    linarith [(bounds r i j).1]
  ha_le_b j := (bounds r i j).2.1
  hlast hj := by
    have q := coordpowers (z:=0) t h (by simpa using unit r) (Nat.sub_lt hj Nat.one_pos)
    change 100*((r.g:ℝ)+1)*(ε+levels r (i+1)) < lo r i (r.J-1)/1000
    norm_num at q
    linarith only [q,(bounds r i (r.J-1)).1]

theorem stage (t : Tiny r ε) (h : i ≤ r.g) (b : j < r.J) :
    100000*levels r (i+1) < lo r i j ∧ lo r i j < (params r i).chi/10000 :=
  PinMoment.stage_gaps (list t i h) ⟨j,b⟩

theorem limit (r : Coordinates.Range) (i : ℕ) :
    (params r i).chi/5 ≤ min r.α r.σ := by
  have b : (params r i).nu ≤ r.p.nu := at_most r i
  unfold Coordinates.Range.σ LocalTestParams.chi
  exact le_min (by linarith [r.hα,r.ha]) (by linarith)


end
end CoulombR12.Scales
