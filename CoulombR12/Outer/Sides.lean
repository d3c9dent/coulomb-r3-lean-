import CoulombR12.Outer.Switch

/-! When a short encounter must be removed, its physical law has quantitative mass on both sides of the time gap. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

def share (cal : Calibration B) (u : Settings) := cal.lower/(u.A*Dates.cost cal u)
lemma share_pos (cal : Calibration B) (u : Settings) : 0 < share cal u := by
  unfold share Dates.cost Calibration.qf
  positivity [cal.lp,cal.cp,cal.hp,cal.pos2,cal.pos3,B.hT,u.ap,zero_lt_one.trans_le cal.cq]

def short (cal : Calibration B) (e : LocalEdge P) :=
  centralK cal * duration e ≤ cell B.T B.L0/16

theorem inner_mass (u : Settings) (h : Graph.Setup P) (app : cal.Applies e)
    (q : short cal e) :
    share cal u / Real.log P.N^2 * Dates.mass B u e ≤ (physical B u e).real (inner B e 16) := by
  have sub : band e (centralK cal) ⊆ inner B e 16 := fun _ z =>
    le_trans (show _ ≤ centralK cal * duration e from z) q
  let _ := (h.omega B u e).finite
  have a := (centre_mass u h app).trans (measureReal_mono (μ:=physical B u e) sub)
  have s := log_pos_of_three_le h.n₃
  have c : 0 < Dates.cost cal u := by
    unfold Dates.cost Calibration.qf
    positivity [cal.cp,cal.hp,cal.pos2,cal.pos3,B.hT,u.ap,zero_lt_one.trans_le cal.cq]
  apply (mul_le_mul_of_nonneg_left (mass_upper u h.n₃ app) (by positivity [share_pos cal u])).trans
  refine le_trans (le_of_eq ?_) a
  have := u.ap
  unfold share
  field_simp

theorem separated (s : Ready cal u p Λ d M P) (iso : Isolated B e u.ε)
    (q : short cal e) (f : remote B u e) :
    share cal u / Real.log P.N^2 * Dates.mass B u e ≤ (physical B u e).real (inner B e 16) ∧
    Dates.mass B u e/25 ≤ (physical B u e).real (inner B e 4)ᶜ ∧
    ∀ t ∈ inner B e 16, ∀ v ∈ (inner B e 4)ᶜ, 3*cell B.T B.L0/16 < |t-v| := by
  refine ⟨inner_mass u s.setup (s.cert e iso) q,f,?_⟩
  intro t ht v hv
  have lo : cell B.T B.L0/4 < |v-centre e| := lt_of_not_ge hv
  have up : |t-centre e| ≤ cell B.T B.L0/16 := ht
  linarith only [lo,up,abs_sub_le v t (centre e),abs_sub_comm t v]


end
end CoulombR12.Outer
