import CoulombR12.TerminalDetails.Split

/-! Both launch tolerances are little-o of p_z, which itself is little-o of the fine radius. Keep the bridge debit in the common post-launch loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TerminalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Returns Exceptional Asymptotics
open CoulombR12.Tree (μ₁)
open Initial (ud regularity)
open FirstEquality (power power_le power_plus)
open LaunchPrice (cut scale)
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size Scales.levels
variable {n J₀ : ℕ} {T C L D c p r q d x y v Q ψ τ ε b a δ G M N : ℝ}
    {K K' : Set PhasePoint} {X Y Z : Curve} {P : Density T}
    {w : Coordinates.Range}

open PaperPowers
variable {ζ : ℝ} (h : Earlier w J₀ ψ ζ)

include h in
theorem bounds : ψ < μ₁ ∧ 0 < ψ := by
  have g := h.marks.fine.trans_le ((min_le_right ..).trans
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  have m : (1:ℝ) ≤ ((w.g:ℝ)+1)^2 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have x : ψ ≤ theta J₀ ψ := by
    unfold theta
    linarith only [h.marks.pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J₀) h.marks.pos.le]
  have y := le_mul_of_one_le_left (h.marks.pos.le.trans x)
    ((show (1:ℝ) ≤ 10^8 by norm_num).trans (le_mul_of_one_le_right (by norm_num) m))
  exact ⟨lt_of_le_of_lt (x.trans y) g,h.marks.pos⟩

include h in
theorem tolerances (C r : ℝ) :
    ((fun n : ℕ => C * Real.log (n:ℝ)^r * (n:ℝ)^(-(1/2:ℝ)+(ψ/2)/5)) =o[atTop]
      (fun n : ℕ => scale n)) ∧
    ((fun n : ℕ => C * Real.log (n:ℝ)^r * (n:ℝ)^(-(1/2:ℝ)+24*μ₁)) =o[atTop]
      (fun n : ℕ => scale n)) ∧
    ((fun n : ℕ => scale n) =o[atTop] LaunchTest.fine) := by
  have c : μ₁ < 1/10^6 := by norm_num [μ₁,Tree.μ₀,Tree.d₀,Fan.η]
  have y : -(0.4992:ℝ) < -(0.499:ℝ) := by norm_num
  unfold scale LaunchTest.fine
  refine ⟨OrdinaryPins.small (by linarith only [c,(bounds h).1]) C r,
    OrdinaryPins.small (by linarith only [c]) C r,?_⟩
  simpa only [one_mul] using OrdinaryPins.term y 1

include h in
theorem remaining (a : d = Scales.maximum w ∨ d = 2*w.p.lam) (g : G ≤ w.g)
    (t : τ ≤ w.p.nu) (tp : 0 ≤ τ) :
    TwoWeights.loss w + ψ + (ψ/2)/20 + 12*d*G + 10*τ < Fan.η/100 := by
  have z := (both_losses h t a).1
  have m := mul_le_mul_of_nonneg_left g
    (by positivity [AnglePayment.bridges h a] : (0:ℝ) ≤ 12*d)
  have u : 0 ≤ 100*(w.g:ℝ)*theta J₀ ψ := by unfold theta;positivity [h.marks.pos]
  have p : μ₁/100+2*μ₁ < Fan.η/100 := by norm_num [μ₁,Tree.μ₀,Tree.d₀,Fan.η]
  unfold TwoWeights.loss
  linarith only [z,m,u,p,(bounds h).1,tp,h.marks.pos]

end
end CoulombR12.TerminalDetails
