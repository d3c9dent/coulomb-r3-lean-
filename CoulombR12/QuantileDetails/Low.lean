import CoulombR12.Outer.Compatibility
import CoulombR12.CycleTimes.Basic

/-! The three estimates preceding the outer quantile split. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.QuantileDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Outer
open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}
open Moments
variable (w : Lane cal u r Λ d M l P)
variable {C A' : Finset (Sym2 (Fin n))} {j₁ i₁ : Sym2 (Fin n)}
    {S : Set (Sym2 (Fin n))} {Δ : ℝ} {U V' : Set ℝ}

/-- Physical scales at a low isolated unmarked edge. The bound on width
uses only density on the interquartile interval. -/
theorem low (h : Graph.Setup P) (app : cal.Applies e) (off : ¬marked B u.ψ e)
    (small : primary e ≤ P.N^(-u.ψ/100)) :
    duration e ≤ 2*spread cal u * Real.log P.N^2 * diam (Dates.middle B u e) ∧
    (e.dStar u.Tbar).real univ ≤ ((cal.c^2)⁻¹*cal.Cq+cal.K3)*P.N^(-u.ψ/100) ∧
    Dates.mass B u e ≤ Dates.cost cal u * Real.log P.N * P.N^(1/3-u.ψ/100) := by
  have wi := CycleTimes.width u h app
  have wd : diam (Dates.middle B u e) = quart B u e :=
    Real.diam_Icc ((h.omega B u e).mono P.t₁ (by norm_num : (1:ℝ)/4 ≤ 3/4))
  rw [wd]
  have a := mass_upper u h.n₃ app
  obtain ⟨F,q,f,_,y,t,g,_⟩ := app
  have kc : F.K₃ = cal.K3 := (constants F t g f).2
  have id : F.Dscale = primary e := by rw [F.peak_eq,q];rfl
  refine ⟨wi,?_,?_⟩
  · have z := (F.DStar_mass u.tp).2
    rw [id,kc,y,f] at z
    exact z.trans (mul_le_mul_of_nonneg_left small
      (by positivity [cal.cp,zero_lt_one.trans_le cal.cq,cal.pos3]))
  have np : 1 ≤ P.N := by linarith [h.n₃]
  have q₁ : P.N^(-(1/3:ℝ)) ≤ F.Q := by
    rw [q]
    exact (Real.rpow_le_rpow_of_exponent_le np
      (by linarith [u.pp] : -(1/3:ℝ) ≤ -(1/3:ℝ)+10*u.ψ)).trans (eligible off).le
  have z : F.Wscale ≤ P.N^(1/3-u.ψ/100) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN (-(1/3:ℝ)))
    rw [← Real.rpow_add P.hN,show -(1/3:ℝ)+(1/3-u.ψ/100) = -u.ψ/100 by ring]
    exact (mul_le_mul_of_nonneg_right q₁ F.Wscale_pos.le).trans
      (((F.Dscale_eq.symm.trans id).le).trans small)
  have co : 0 < Dates.cost cal u := by
    unfold Dates.cost Calibration.qf
    positivity [B.hT,cal.pos2,cal.pos3,cal.hp,zero_lt_one.trans_le cal.cq,cal.cp,u.ap]
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg co.le (Real.log_nonneg np)))
  rw [Profile.Wscale,q] at z
  exact z

end
end CoulombR12.QuantileDetails
