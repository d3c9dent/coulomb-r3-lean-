import CoulombR3.Section3.CoordinatesRange

/-! R12 coordinate levels. The original ATG levels have no reserve for the number of common cells in the marked transfer estimate. -/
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
attribute [local irreducible] Powers.wide Powers.fine Coordinates.Range.g
  Coordinates.Range.R Sync.size

/-- At every level shrink the first entry to reserve the entire
summation loss 100 G b₊, also for arbitrarily large finite G. -/
def shrink (r : Coordinates.Range) (x : ℝ) := x/((r.g:ℝ)+1)

lemma shrink_pos (r : Coordinates.Range) (xp : 0 < x) : 0 < shrink r x := by
  unfold shrink; positivity

lemma shrink_le (r : Coordinates.Range) (xp : 0 < x) : shrink r x ≤ x :=
  div_le_self xp.le (le_add_of_nonneg_left (by positivity))

/-- The extra factor x reserves room for the number of common cells.
The initial level can be chosen with (J₀+1)ν₁ ≤ 1 after fixing the field. -/
def step (r : Coordinates.Range) (x : ℝ) :=
  min (x/2) (fine r.g r.α (shrink r x) (r.J-1)*x/(10^12*((r.g:ℝ)+1)))

def levels (r : Coordinates.Range) (i : ℕ) : ℝ :=
  Nat.rec r.p.nu (fun _ t => step r t) i

theorem start (r : Coordinates.Range) : levels r 0 = r.p.nu := rfl
theorem succ (r : Coordinates.Range) (i : ℕ) :
    levels r (i+1) = step r (levels r i) := rfl

theorem step_bounds (r : Coordinates.Range) (xp : 0 < x) :
    0 < step r x ∧ step r x < x ∧
    10^12*((r.g:ℝ)+1)*step r x ≤ fine r.g r.α (shrink r x) (r.J-1)*x := by
  have q := (fine_bounds r.ha (shrink_pos r xp) r.g (r.J-1)).1
  refine ⟨by unfold step; positivity,(min_le_left ..).trans_lt (by linarith),?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)

lemma pos (r : Coordinates.Range) (i : ℕ) : 0 < levels r i := by
  induction i with
  | zero => exact r.p.hnu_pos
  | succ i h => exact (step_bounds r h).1

lemma mono (r : Coordinates.Range) : StrictAnti (levels r) :=
  strictAnti_nat_of_succ_lt fun i => (step_bounds r (pos r i)).2.1

def params (r : Coordinates.Range) (i : ℕ) : LocalTestParams :=
  { r.p with
    nu := levels r i
    hnu_pos := pos r i
    hnu_lt := ((mono r).antitone (Nat.zero_le i)).trans_lt r.p.hnu_lt }

theorem initial (r : Coordinates.Range) : params r 0 = r.p := by
  simp only [params,start]

def lo (r : Coordinates.Range) (i : ℕ) := fine r.g r.α (shrink r (levels r i))
def hi (r : Coordinates.Range) (i : ℕ) := wide r.g r.α (shrink r (levels r i))

lemma bounds (r : Coordinates.Range) (i j : ℕ) :
    0 < lo r i j ∧ lo r i j < hi r i j ∧ lo r i j < r.α ∧
    lo r i j * (Sync.size r.g (hi r i j):ℝ) < min r.α (1/100) :=
  fine_bounds r.ha (shrink_pos r (pos r i)) r.g j

lemma first_upper (r : Coordinates.Range) (i j : ℕ) :
    hi r i j ≤ r.p.nu/10^8 := by
  apply ((Powers.wide_anti r.ha (shrink_pos r (pos r i)) r.g).antitone (Nat.zero_le j)).trans
  rw [Powers.wide_first]
  exact div_le_div_of_nonneg_right ((shrink_le r (pos r i)).trans
    ((mono r).antitone (Nat.zero_le _))) (by norm_num)

def maximum (r : Coordinates.Range) := hi r 0 0

theorem greatest (r : Coordinates.Range) (i j : ℕ) : hi r i j ≤ maximum r := by
  apply ((Powers.wide_anti r.ha (shrink_pos r (pos r i)) r.g).antitone (Nat.zero_le j)).trans
  simp only [maximum,hi,Powers.wide_first,shrink]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((mono r).antitone (Nat.zero_le i)) (by positivity)) (by norm_num)

theorem reserve (r : Coordinates.Range) : 100*((r.g:ℝ)+1)*maximum r < r.p.nu := by
  rw [maximum,hi,Powers.wide_first,shrink,start]
  have t : 0 < (r.g:ℝ)+1 := by positivity
  field_simp
  linarith [r.p.hnu_pos]

lemma slots (r : Coordinates.Range) (p : 0 < ε) (h : ε < levels r (r.g+1)/100000) :
    Pins.Slots r.g (levels r) ε := ⟨p,h,fun i _ => mono r (Nat.lt_succ_self i)⟩

def Tiny (r : Coordinates.Range) (ε : ℝ) :=
  0 < ε ∧ ε ≤ levels r (r.g+1) ∧ ε < min r.α r.σ/100

theorem small (r : Coordinates.Range) : ∀ᶠ ε : ℝ in 𝓝[>] 0, Tiny r ε := by
  have p : 0 < min r.α r.σ/100 := by positivity [r.ha,r.lower]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pos r (r.g+1))),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with t tp a b
  exact ⟨tp,le_of_lt a,b⟩

end
end CoulombR12.Scales
