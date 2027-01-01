import CoulombR12.OccupiedCycle.Gain

/-! The parallel two-test integral with the original spatial and speed constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OccupiedCycle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (Data mult count cut inflate amount toll)
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {r u s t d a T C R : ℝ} {K : Set PhasePoint} {F : FlowData a T}
  {D B η D₁ δ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ}
  {l h b w f v k e g b₁ b₂ b₃ b₄ : V} {Z : V → Motion} {p q J x : V → ℝ}
  {G E : Set (V → ℝ)} {Y M U W₁ Q : ℝ}
open CycleIntegral (Plan orbits localFee)
open CycleRate (coin)
open CycleFunds (volumeCap volume_bound)
open Spread (atom)
open Returns.Chart (Dates Twin)
variable {N L κ ξ : ℝ} {z₁ z₂ : PhasePoint} {S : Threshold W ν}

def both (P : Density T) (K : Set PhasePoint) (C p q r u : ℝ) (t : Dates) (z : Twin) :=
  let U := orbit P 0
  (K ×ˢ K).indicator (fun y =>
    atom C p q (U t.1 y.1-U t.1 y.2) * atom C r u (U t.2 y.1-U t.2 y.2)) z

def separated (a T d C p q r u : ℝ) :=
  {v : Dates | v ∈ CycleLong.dates a T ∧ d ≤ |v.2-v.1| ∧
    (v.1 < 0 → |v.1| *q ≤ C*p) ∧ (v.2 < 0 → |v.2| *u ≤ C*r)}

variable {p q : ℝ}

lemma double (F : FlowData a T) (cp : 1 ≤ C)
    (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u) (t : Dates) (z : Twin) :
    both F.toDensity K C p q r u t z ≤ ENNReal.ofReal ((C^7)^2) *
      CycleIntegral.parallelTests F.toDensity K (C^2*p) (C*q) (C^2*r) (C*u) t z := by
  have h := zero_lt_one.trans_le cp
  dsimp only [both,CycleIntegral.parallelTests]
  by_cases l : z ∈ K ×ˢ K
  · rw [indicator_of_mem l,indicator_of_mem l,ENNReal.ofReal_pow (by positivity : 0 ≤ C^7),
      sq,mul_mul_mul_comm]
    exact mul_le_mul' (scale cp pp qp _) (scale cp rp up _)
  rw [indicator_of_notMem l]
  exact bot_le

lemma pair_bound (F : FlowData a T) (cp : 1 ≤ C)
    (paid : Price F.toDensity K a d (C^4) B η n)
    (pp : 0 < p) (cap : p ≤ C^2) (qp : 0 < q) (rp : 0 < r)
    (low : (n:ℝ)^(-B) ≤ r) (up : 0 < u) :
    (∫⁻ t in separated a T d C p q r u, ∫⁻ z, both F.toDensity K C p q r u t z) ≤
      ENNReal.ofReal (C^12 * CycleBox.price^2 * (n:ℝ)^η/(q*u)) := by
  have h := zero_lt_one.trans_le cp
  have l : C^2*p ≤ C^4 :=
    (mul_le_mul_of_nonneg_left cap (sq_nonneg _)).trans_eq (by ring)
  have m : (n:ℝ)^(-B) ≤ C^2*r := low.trans (le_mul_of_one_le_left rp.le (one_le_pow₀ cp))
  have b := CycleIntegral.parallel F.toDensity paid (by positivity) l
    (mul_pos h qp) (by positivity) m (mul_pos h up)
  have sub : separated a T d C p q r u ⊆ far a T d (C^2*p) (C*q) (C^2*r) (C*u) :=
    fun _ y => ⟨y.1,y.2.1,negative cp y.2.2.1,negative cp y.2.2.2⟩
  refine le_trans (b:=ENNReal.ofReal ((C^7)^2) * _) ?_
    ((mul_le_mul' le_rfl b).trans_eq ?_)
  · rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_set sub).trans (lintegral_mono fun t => ?_)
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (double F cp pp qp rp up t)
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Fixed positive separation with either sign of either date. -/
theorem parallel (F : FlowData a T) (h : returnCondition W F.toDensity)
    (S : Threshold W ν) (R : ℝ) (hd : 0 < d) (small : a ≤ d/4)
    (cp : 1 ≤ C) (pb : 0 < B) (pe : 0 < η) (pk : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ K ⊆ closedBall (0:PhasePoint) R, IsCompact K → Buffered S κ n K →
      ∀ p q r u : ℝ, 0 < p → p ≤ C^2 → 0 < q → 0 < r → (n:ℝ)^(-B) ≤ r → 0 < u →
        (∫⁻ t in separated a T d C p q r u, ∫⁻ z, both F.toDensity K C p q r u t z) ≤
          ENNReal.ofReal (C^12 * CycleBox.price^2 * (n:ℝ)^η/(q*u)) := by
  have p₀ := zero_lt_one.trans_le cp
  filter_upwards [charged F h S R hd small (pow_pos p₀ 4) pb pe pk]
    with n pay K sub m buf p q r u
  exact pair_bound F cp (pay K sub m buf)

end
end CoulombR12.OccupiedCycle
