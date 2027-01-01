import CoulombR12.InitialMarks.First
import CoulombR12.InitialMarks.Kernel

/-! The three-label cost with the two speed regimes, the slow term, and the physical threshold N^(-1/100). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InitialMarks
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial Passages.Marks
variable {n k : ℕ} {a T b C D N A R Q c L ψ η p : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {x z : PhasePoint} {K K' J : Set PhasePoint}
  {S : Threshold W (law F.extended)}
set_option synthInstance.maxSize 8192

def physical (F : FlowData a T) (N A p : ℝ) :=
  InitialDetails.fee (original F.extended) A p * N^(-99*p/100)

def triple (F : FlowData a T) (N A ψ p : ℝ) :=
  N^3 * (firstFee F * N^(-2+60*ψ)) * (physical F N A p + row F N ψ)

theorem computed (F : FlowData a T) (n : ℕ) (m : MeasurableSet J)
    (r : ∀ z, (law F.extended).real (edge F n ψ J z) ≤ row F n ψ)
    (hn : 3 ≤ (n:ℝ)) (ha : 0 < A) (hp : 0 < p) (ht : 2*p < 3) :
    (sibling F n m r hn ha hp ht).price =
      ENNReal.ofReal (physical F n A p + row F n ψ) := by
  have np : 0 < (n:ℝ) := by linarith
  have f := InitialDetails.fee_nn (original F.extended) ha p
  rw [add_comm,ENNReal.ofReal_add (row_nn F (by linarith) ψ)
    (by unfold physical; positivity)]
  change _ + ENNReal.ofReal (_ * (n:ℝ)^(-p*(1+Start.heavy))) = _
  rw [show -p*(1+Start.heavy) = -99*p/100 by unfold Start.heavy;ring]
  rfl

def adjacent (F : FlowData a T) (n : ℕ) (A ψ : ℝ) (J : Set PhasePoint) :=
  {y : State n | (∀ i, y i ∈ J) ∧ ¬lone F ψ A y}

theorem bound (F : FlowData a T) (g : fineMark ψ) (ha : 0 < A) (hp : 0 < p) (ht : 2*p < 3)
    (h : returnCondition W F.toDensity) (S : Threshold W (law F.extended)) (cp : 0 < c)
    (buf : ∀ n, Buffered S c n (inner F S n)) :
    ∀ᶠ n : ℕ in atTop, ∀ {J : Set PhasePoint}, Region F S c n J →
      samples F.extended (Fin n) (adjacent F n A ψ J) ≤ ENNReal.ofReal (triple F n A ψ p) := by
  filter_upwards [first F g h S cp buf,rows F g S c,eventually_ge_atTop 3] with n q r a J v
  have hn : 3 ≤ (n:ℝ) := by exact_mod_cast a
  have np : 0 < (n:ℝ) := by linarith
  let f := sibling F n v.meas (r v) hn ha hp ht
  refine (measure_mono (subset F n v.meas (r v) hn ha hp ht)).trans
    ((crowded_bound f (ticket_meas F n ψ v.meas) n).trans ?_)
  have t := (ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (q v.sub))
  have eq : f.price = _ := computed F n v.meas (r v) hn ha hp ht
  rw [eq,triple,ENNReal.ofReal_mul (by positivity [first_nn F]),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)^3),ENNReal.ofReal_pow (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast,mul_assoc,mul_comm (ENNReal.ofReal (firstFee F * (n:ℝ)^(-2+60*ψ)))]
  exact mul_le_mul_right (mul_le_mul_right t _) _

end
end CoulombR12.InitialMarks
