import CoulombR12.PhysicalCost.Theorem

/-! Primary height and mass forced by each of the three unmarked tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairStage
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)

def Log (cal : Calibration F.base) (A : Graph.Settings) (n : ℕ) (γ : ℝ) :=
  A.A / cal.lower * Real.log (n:ℝ) ≤ (n:ℝ)^γ

theorem logs (cal : Calibration F.base) (A : Graph.Settings) (pos : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, Log cal A n γ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_log_lt_power pos (div_pos A.ap cal.lp))] with n h
  exact h.le

lemma peak (h : Graph.Setup P)
    (occ : Marks.noMark e σ A.Tbar A.A A.ψ s P.t₁) :
    P.N^(-A.ψ/40) ≤ primary e := by
  have a := Marks.trace h.h0 e
  have p : 0 < primary e := a.hpos a.first_mem
  have y : Marks.again e s P.t₁ ≤ primary e := a.bounded s
  rcases occ with ⟨_,u⟩|u|⟨_,u⟩
  · exact u.trans y
  all_goals
    apply le_of_sq_le_sq _ p.le
    rw [←Real.rpow_mul_natCast P.hN.le]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith [h.n₃] : 1 ≤ P.N) ?_)
      (u.trans ((mul_le_mul_of_nonneg_left y p.le).trans (sq (primary e)).symm.le))
    push_cast;linarith [A.pp]

lemma conversion (z : Dates.Ready cal A w.p Λ d M P) (lg : Log cal A n γ)
    (iso : Isolated F.base e A.ε) :
    primary e ≤ P.N^γ * e.initialScale * Marks.weight e σ A.Tbar A.A := by
  have p := Volume.lower_peak (z.cert _ iso) z.setup.n₃ A
  have s : P.N = n := z.size
  have l : A.A / cal.lower * Real.log P.N ≤ P.N^γ := by rw [s];exact lg
  apply le_of_mul_le_mul_left _ cal.lp
  refine p.trans ?_
  change A.A * Real.log P.N * Marks.weight e σ A.Tbar A.A * e.initialScale ≤ _
  have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ cal.lp).mp (show A.A * Real.log P.N / cal.lower ≤ P.N^γ from
      by rwa [←div_mul_eq_mul_div])) (z.setup.pos e).le)
    (show 0 ≤ Marks.weight e σ A.Tbar A.A from measureReal_nonneg)
  linarith only [j]

lemma floor (z : Dates.Ready cal A w.p Λ d M P) (lg : Log cal A n γ)
    (g : γ ≤ A.ψ/40) (iso : Isolated F.base e A.ε)
    (occ : Marks.noMark e σ A.Tbar A.A A.ψ s P.t₁) :
    P.N^(-(A.ψ/20)) ≤ Marks.weight e σ A.Tbar A.A := by
  have p := (peak z.setup occ).trans (conversion z lg iso)
  have l : e.initialScale ≤ 1 := min_le_left .. 
  have l₁ := p.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Real.rpow_nonneg P.hN.le _) l)
    (show 0 ≤ Marks.weight e σ A.Tbar A.A from measureReal_nonneg))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN γ)
  rw [←Real.rpow_add P.hN]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith [z.setup.n₃] : 1 ≤ P.N)
    (by linarith)).trans l₁

end
end CoulombR12.PairStage
