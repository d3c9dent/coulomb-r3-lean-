import CoulombR12.Budget.Rate
import CoulombR3.Section3.PlainDecay

/-! Plain rank threshold and the three gains in Step 3. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Budget
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages
open Coordinates.Range (Branch)
open TreeVolume (Ed bridges)
open FirstEquality (Ticket Tickets coefficient power power_le power_plus power_times
  power_zero power_one power_nn boundAt entryFee encode size_tree)
open CoulombR12.Tree (d₀)
open Ranks (saved)
open Selection (due count levels baseCost)
variable {n k b r i j g m M₀ : ℕ} {a σ D Z d M K ε N β v C Y x y : ℝ}
    {B : VlasovBackground} {w : Coordinates.Range} {A : Graph.Settings} {H : Full n}
    {F : FlowData a σ} {q : Branch H}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size

structure Conditions (w : Coordinates.Range) (v : ℝ) (r M₀ : ℕ) : Prop where
  pos : 0 < v
  threshold : 10^4*(Ranks.limit r M₀:ℝ)/d₀ < w.K
  cost : (w.g:ℝ)*(w.ζ+26*v) < d₀/10

lemma conditions (p : 0 < v) (l : v ≤ w.p.lam)
    (h : 10^4*(Ranks.limit r M₀:ℝ)/d₀ < w.K)
    (c : (w.g:ℝ)*(w.ζ+24*w.p.lam+w.α) < d₀/100) : Conditions w v r M₀ := by
  refine ⟨p,h,?_⟩
  have a := mul_le_mul_of_nonneg_left
    (show w.ζ+26*v ≤ 2*(w.ζ+24*w.p.lam+w.α) by
      linarith [w.hz,w.ha,w.p.hlam_pos]) (Nat.cast_nonneg (α:=ℝ) w.g)
  linarith [Tree.pos]

def margin (w : Coordinates.Range) := min (w.δ/2) (d₀/4)
def slack (w : Coordinates.Range) := min (w.δ/4) (d₀/10)
lemma margin_pos (w : Coordinates.Range) : 0 < margin w :=
  lt_min (half_pos w.hd) (by positivity [Tree.pos])
lemma slack_pos (w : Coordinates.Range) : 0 < slack w := by
  unfold slack
  exact lt_min (by positivity [w.hd]) (by positivity [Tree.pos])

lemma one : d₀ ≤ 1 := by norm_num [Tree.d₀,Fan.η]

lemma Conditions.small (h : Conditions w v r M₀) (u : g < Ranks.limit r M₀) :
    1-d₀/4 < rankThreshold w.K w.δ g := by
  have k := (div_lt_iff₀ Tree.pos).mp h.threshold
  have v : (g:ℝ) < Ranks.limit r M₀ := by exact_mod_cast u
  have p : 0 < (w.K:ℝ) := by have := w.hk; positivity
  have q := one
  have l : (g:ℝ) ≤ w.K := by nlinarith
  rw [rankThreshold,ite_eq_left (by exact_mod_cast l : g ≤ w.K)]
  have z : (1+w.δ+1/20)*g/w.K < d₀/4 := by
    rw [div_lt_iff₀ p]
    have y := mul_le_mul_of_nonneg_right (show 1+w.δ+1/20 ≤ 2 by
      linarith [w.hd',w.hu]) (Nat.cast_nonneg (α:=ℝ) g)
    linarith
  linarith [w.hd]

def expect (w : Coordinates.Range) (r M₀ g : ℕ) :=
  if g = 0 then 1+w.δ/2 else if g < Ranks.limit r M₀ then 1-d₀/2 else -35

def gain (w : Coordinates.Range) (r M₀ g : ℕ) :=
  if g = 0 then w.δ/2 else if g < Ranks.limit r M₀ then d₀/4 else 34

lemma gain_le (w : Coordinates.Range) (r M₀ g : ℕ) : margin w ≤ gain w r M₀ g := by
  unfold gain margin
  split_ifs
  · exact min_le_left ..
  · exact min_le_right ..
  exact min_le_of_right_le (by linarith [one])

end
end CoulombR12.Budget
