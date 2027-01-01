import CoulombR12.Unforced.Zone
import CoulombR12.Unforced.Compare

/-! The second launch test forces the full ball into the union of the two exceptional preimages. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unforced
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open TreeVolume
open Primitive (Signal Accurate full)
open Flight (Billed)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
open scoped Interval
variable {p : RoughPin} {z : PhasePoint} {g : ℝ → R3} {P : Density T}
    {τ Q y₀ u ξ : ℝ} {U : Pins.Calibration} {K₀ : KeplerSolution}
    {r₀ : LocalEdge B} {H : Force T}
attribute [local irreducible] Force.go

open Comparison (Facts strongPin)
open Passages.Angles
variable (h : Stopped F w A D Z Λ w₀ hn hc x)
    (facts : Facts cal w A B) (strong : strongPin B T A r₀)
variable (acc : Accurate full F w A B) (sig : Signal full B a T C A i g)
variable {E : Set PhasePoint} {c : ℝ}

def double (F : FlowData a T) (ig : Integrable g) (E : Set PhasePoint) :=
  E ∪ reset F ig ⁻¹' E

theorem double_cost (F : FlowData a T) (ig : Integrable g) (u : Billed C r E) :
    Billed (2*C) r (double F ig E) := by
  obtain ⟨m,l,p⟩ := u
  have y := reset_volume F ig
  have v := y.measure_preimage m.nullMeasurableSet
  have a : volume (reset F ig ⁻¹' E) ≠ ⊤ := v.trans_ne l
  refine ⟨m.union (m.preimage y.measurable),?_,?_⟩
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨l,a⟩) (measure_union_le ..)
  unfold double
  refine (measureReal_union_le _ _).trans ?_
  rw [y.measureReal_preimage m.nullMeasurableSet,two_mul,add_mul]
  exact add_le_add p p

structure Screen (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (c₀ d₁ D₁ : ℝ) (m₁ n : ℕ) (C c : ℝ) (E : Set PhasePoint) : Prop where
  zone : Zone F S c₀ d₁ D₁ m₁ n c (bound F c₀+C*growth F.toDensity) E
  cp : 0 ≤ C
  dn : 0 ≤ D₁
  small : growth F.toDensity * (impact_fee F w C * grain n) ≤ coarse n
  layer : coarse n ≤ c₀*S.s n
  radius : ∀ z x₀ : PhasePoint, x₀ ∈ Initial.inner F S n →
    dist z x₀ ≤ Restoration.R Flight.precision n → ‖z‖ ≤ bound F c₀

theorem screen (ok : returnCondition W F.toDensity) (safe : Flight.Safe F S c₀)
    (w : Coordinates.Range) (cp : 0 < c₀) (dn : 0 ≤ D₁) (dp : 0 < d₁) (m₁ : ℕ) (p : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ E, Screen F S w c₀ d₁ D₁ m₁ n C c E := by
  have gn := (growth_pos F.toDensity).le
  obtain ⟨c,cp₁,b⟩ := zones ok safe cp dn dp m₁
    (le_add_of_nonneg_right (mul_nonneg p gn))
  refine ⟨c,cp₁,?_⟩
  filter_upwards [b,room (mul_nonneg gn (impact_fee_nn F w p)),
    Flight.room F S cp (show (0:ℝ)<0.001 by norm_num) 1,Flight.radial F S cp] with n v y l r
  rw [mul_assoc] at y
  rw [one_mul] at l
  obtain ⟨E,f⟩ := v
  exact ⟨E,f,p,dn,y,l,r⟩

include h acc sig in
theorem cover (b : Screen F S w c₀ d₁ D₁ m₁ n C c E)
    (e : x.val i ∈ Initial.inner F S n) (v : Ends T n C τ g)
    (bad : Flight.Fails F S c₀ d₁ D₁ m₁ x i B.t₁ (coarse n)) :
    closedBall (x.val i) (Restoration.R Flight.precision n) ⊆ double F sig.int E := by
  intro z j
  by_contra a
  have d := mem_closedBall.mp j
  have m := b.radius _ _ e d
  have r := b.zone.holds _ (m.trans
    (le_add_of_nonneg_right (mul_nonneg b.cp (growth_pos _).le))) (fun u => a (.inl u))
  have q := b.zone.holds _ ((reset_norm sig z h.setup.size b.cp).trans
    (add_le_add_left m _)) (fun u => a (.inr u))
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have l := b.small
  have z₁ := split (comparisons h acc sig b.cp v d) (Flight.buffer (F:=F) (l.trans b.layer))
    (show _ + coarse n ≤ 2*coarse n by linarith only [l])
    (by unfold Kick.step;positivity) b.dn (coarse_pos np).le
    (mul_nonneg (impact_fee_nn F w b.cp) (grain_pos np).le) r q
  exact (z₁.trans_lt b.zone.paid).not_ge bad

end
end CoulombR12.Unforced
