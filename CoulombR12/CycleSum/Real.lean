import CoulombR12.CycleTime.Extra

/-! A real-valued comparison for the weighted trace on a measurable time slice. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleSum
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}
variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}
  {Y M x₀ y₀ : ℝ}

def total (q : V → ℝ) := CycleBox.price^(Fintype.card V) * (∏ i, q i)^2

lemma total_nn (q : V → ℝ) : 0 ≤ total q :=
  mul_nonneg (pow_nonneg price_pos.le _) (sq_nonneg _)

lemma scale_eq (q : V → ℝ) : CycleBox.scale q = ENNReal.ofReal (total q) := by
  unfold scale total
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg price_pos.le (sq_nonneg _)),
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow]

lemma square_root {a b : ℝ≥0∞} (h : a^2 ≤ b^2) : a ≤ b := by
  have u := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast_mul,← ENNReal.rpow_natCast_mul,
    show ((2:ℕ):ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_one] at u
  exact u

def bill (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (p q : V → ℝ)
    (G : Set (V → ℝ)) := score c K Z p q (volume.restrict G)

lemma square (a : CycleTime.Ready c K Z p q J D C G) (ne : j ≠ i)
    (f : CycleBox.slice c K Z p q i (volume.restrict G) ≤ ENNReal.ofReal x₀)
    (g : CycleBox.slice c K Z p q j (volume.restrict G) ≤ ENNReal.ofReal y₀)
    (xn : 0 ≤ x₀) (yn : 0 ≤ Y)
    (u : total q ^ 2 * (x₀*y₀) ≤ Y^2) :
    bill c K Z p q G ≤ ENNReal.ofReal Y := by
  apply square_root
  have h := CycleBox.pair c ne a.mkSet a.orbit (volume.restrict G)
    ((ae_restrict_mem a.meas).mono a.mp) a.pp a.qp
  refine h.trans ((mul_le_mul' le_rfl (mul_le_mul' f g)).trans ?_)
  rw [scale_eq,← ENNReal.ofReal_pow (total_nn q),← ENNReal.ofReal_mul xn,
    ←ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_pow yn]
  exact ENNReal.ofReal_le_ofReal u

def rate (c : Circuit V) (q J : V → ℝ) (D C : ℝ) (i j : V) :=
  total q ^ 2 * (CycleTime.size c q J D C i*C * (CycleTime.size c q J D C j*C))

lemma plain (a : CycleTime.Ready c K Z p q J D C G) (ne : j ≠ i)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (yn : 0 ≤ Y) (u : rate c q J D C i j ≤ Y^2) :
    bill c K Z p q G ≤ ENNReal.ofReal Y :=
  square a ne (a.ordinary i lo) (a.ordinary j hi)
    (mul_nonneg (a.pos i).le (by linarith [a.cp])) yn u

end
end CoulombR12.CycleSum
