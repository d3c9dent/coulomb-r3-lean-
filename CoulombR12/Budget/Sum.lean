import CoulombR12.Budget.Front
import CoulombR12.Budget.Entry

/-! Both the rank gain and the stamp cap pass through graph summation. -/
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

def exponent (w : Coordinates.Range) (v x : ℝ) (r M₀ g : ℕ) :=
  front w v x g + -saved r M₀ g
def high (w : Coordinates.Range) (v x : ℝ) (g : ℕ) := front w v x g + (3*w.g:ℕ)
def cap (w : Coordinates.Range) (Z : ℝ) (k b : ℕ) :=
  Pins.variationCap Z (Pins.shifts w.g k b)

theorem valid (nn : 1 ≤ (n:ℝ)) (vp : 0 < v)
    (h : Volume.bridgeCost w F.base A n v ≤ power n (13*v))
    (l : (levels n:ℝ≥0∞)^(2*w.g) ≤ power n x) :
    FirstEquality.ValidCost (unit F w A Z C k b).toReal
      (exponent w v x r M₀ g) (high w v x g) (cap w Z k b) (blockCount n)
      (due (g:=g) (n:=n) F w A Z v C k b r M₀) := by
  rintro ⟨H,a₀⟩
  unfold due
  split
  next q =>
    rw [baseCost,Ranks.invoice,←mul_assoc,←mul_assoc,entryFee,
      ite_eq_left (show Fintype.card (encode ⟨H,a₀⟩).1 ≤ 101*blockCount n from q)]
    refine (mul_le_mul_left (front_cost a₀ nn vp h l) _).trans ?_
    rw [normalize (by linarith) _ _ _ _ _ _ unit_fin]
    exact le_rfl
  exact bot_le

def sum (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v C : ℝ) (k b r M₀ g n : ℕ) :=
  ∑ t : Tickets w g n, due F w A Z v C k b r M₀ t

theorem total (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z C : ℝ) (k b r M₀ g : ℕ) (vp : 0 < v) (xp : 0 < x) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop, sum F w A Z v C k b r M₀ g n ≤
      ENNReal.ofReal (J * (n:ℝ)^(exponent w v x r M₀ g+x)) := by
  obtain ⟨J,j,t⟩ := FirstEquality.ticket_sum w
    (unit_real (F:=F) (w:=w) (A:=A) (Z:=Z) (C:=C) (k:=k) (b:=b))
    (exponent w v x r M₀ g) (high w v x g) (cap w Z k b) xp
  refine ⟨J,j,?_⟩
  filter_upwards [bridge w F.base A vp,scales w xp,eventually_ge_atTop 3] with n h l u
  have q : 3 ≤ (n:ℝ) := by exact_mod_cast u
  exact t n (blockCount n) g (by omega) (one_le_blockCount q) _
    (valid (by linarith) vp h l)

end
end CoulombR12.Budget
