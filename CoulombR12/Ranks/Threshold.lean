import CoulombR12.Anchors.High
import CoulombR3.Section3.PlainScale

/-! The packing threshold, the two rank regimes and the full margin after taking a fifth root. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ranks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3
open FirstEquality (power power_nn power_le power_plus power_times power_zero power_one)
open Initial (ud)
open CoulombR12.Tree (d₀ reserve)
variable {n k b r m g j l M₀ : ℕ} {a σ x y : ℝ}

def minimum : ℕ := Nat.ceil (400/Fan.η)
def limit (r M₀ : ℕ) := minimum + packK (2*r+3*minimum) M₀
def saved (r M₀ g : ℕ) := if g = 0 then (0:ℝ) else if g < limit r M₀ then d₀ else 40

def Enough (r : ℕ) := 100*((minimum:ℝ)+1) ≤ (r:ℝ)*d₀

lemma enough : ∃ r, Enough r := by
  obtain ⟨r,m⟩ := exists_nat_gt (100*((minimum:ℝ)+1)/d₀)
  exact ⟨r,((div_lt_iff₀ Tree.pos).mp m).le⟩

lemma Enough.pos (e : Enough r) : 0 < r := by
  by_contra! h
  have u : r = 0 := Nat.eq_zero_of_le_zero h
  unfold Enough at e
  rw [u,Nat.cast_zero,zero_mul] at e
  linarith [Nat.cast_nonneg (α:=ℝ) minimum]

lemma saving : 100 ≤ ud * (minimum:ℝ) := by
  have u : 400/Fan.η ≤ (minimum:ℝ) := Nat.le_ceil _
  have h : Fan.η ≤ ud := by norm_num [Fan.η,ud]
  exact (by norm_num : (100:ℝ) ≤ 400).trans (((div_le_iff₀ Fan.η_pos).mp u).trans
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))))

lemma positive : 0 < minimum := by
  exact Nat.ceil_pos.mpr (div_pos (by norm_num) Fan.η_pos)

lemma pack_le (m : ℕ) (h : k ≤ l) : packK k m ≤ packK l m := by
  unfold packK
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _)
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (Nat.mul_le_mul_left _ h)))

lemma pack (h : limit r M₀ ≤ j+l) (t : l < minimum) :
    packK (2*(r+minimum)) M₀ ≤ j :=
  (pack_le _ (show 2*(r+minimum) ≤ 2*r+3*minimum by omega)).trans (by
    unfold limit at h; omega)

lemma saved_zero (r M₀ : ℕ) : saved r M₀ 0 = 0 := ite_eq_left rfl

lemma free (h : g = 0 ∨ (g < limit r M₀ ∧ 0 < l) ∨ minimum ≤ l) :
    -ud * l ≤ -saved r M₀ g := by
  have e := Initial.ud_pos
  have p := mul_nonneg e.le (Nat.cast_nonneg (α:=ℝ) l)
  rw [neg_mul,neg_le_neg_iff]
  rcases h with rfl|⟨h,q⟩|q
  · rw [saved_zero]; exact p
  · unfold saved
    split
    · exact p
    exact Tree.short_le.trans (le_mul_of_one_le_right e.le (by exact_mod_cast q))
  have u := saving.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr q) e.le)
  unfold saved
  split_ifs <;> linarith only [u,Tree.short_le,show ud < 1 by norm_num [ud]]

lemma faint (e : Enough r) (t : l < minimum) :
    (1.35*(l:ℝ) + -reserve*r)*(1/5) ≤ -(40:ℝ) := by
  unfold Enough at e
  unfold reserve
  have h : (l:ℝ) < minimum := by exact_mod_cast t
  linarith only [h,e,Nat.cast_nonneg (α:=ℝ) minimum]


end
end CoulombR12.Ranks
