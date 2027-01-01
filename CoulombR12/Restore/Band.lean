import CoulombR12.Restore.Bulk

/-! Choose the last positive exponent from the selected list. All stage charges will use this same exponent. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

def last (w : Coordinates.Range) (r : ℕ) := Scales.lo w r (w.J-1)
lemma last_pos (w : Coordinates.Range) (r : ℕ) : 0 < last w r :=
  (Scales.bounds w r _).1
lemma last_le (w : Coordinates.Range) (r : ℕ) (h : j < w.J) : last w r ≤ Scales.lo w r j :=
  (Scales.narrow w r).antitone (by omega)
lemma last_lt (w : Coordinates.Range) (r : ℕ) : last w r < Scales.maximum w :=
  (Scales.bounds w r (w.J-1)).2.1.trans_le (Scales.greatest w r _)
lemma last_small (w : Coordinates.Range) (r : ℕ) : last w r < Scales.levels w r / 10^8 := by
  refine (last_le w r w.active).trans_lt ((Scales.bounds w r 0).2.1.trans_le ?_)
  rw [Scales.hi,Pins.Powers.wide_first]
  exact div_le_div_of_nonneg_right (Scales.shrink_le w (Scales.pos w r)) (by norm_num)

def band (w : Coordinates.Range) (r : ℕ) := last w r/10

theorem room (w : Coordinates.Range) (r : ℕ) :
    10*band w r ≤ (Scales.params w r).chi/2 ∧ 10*band w r ≤ w.p.a/2 ∧
    10*band w r ≤ (Scales.params w r).nu ∧ 10*band w r < Scales.maximum w := by
  have x := last_small w r
  have y := Scales.at_most w r
  have l := last_lt w r
  rw [LocalTestParams.a_eq]
  change 10*(last w r/10) ≤ Scales.levels w r/1000/2 ∧
    10*(last w r/10) ≤ w.p.lam /1000000/2 ∧ 10*(last w r/10) ≤ Scales.levels w r ∧
    10*(last w r/10) < Scales.maximum w
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [l,x,y,w.p.hnu_lt,Scales.pos w r]

lemma slack (h : Scales.Tiny w ε) (i : r ≤ w.g) (p : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1) :
    2*ε < Scales.maximum w ∧ 1000*((Pruning.cells B:ℝ)+1)*Scales.levels w (r+1) < last w r := by
  have a := Scales.coordpowers h i p (Nat.sub_lt w.active Nat.one_pos)
  change _ < last w r / 1000 at a
  have x := last_lt w r
  have e := h.1
  have f := Scales.pos w (r+1)
  have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.g)
    (mul_nonneg (show 0 ≤ (Pruning.cells B:ℝ)+1 by positivity) (add_nonneg e.le f.le))
  constructor <;> linarith only [x,a,e,b,f,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)) e.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)) f.le]

def Extra (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (n : ℕ) :=
  ∀ r ≤ w.g, cal.K3 * (n:ℝ)^(-A.ψ/100) ≤ drag (band w r) n

theorem extra (cal : Calibration B) (z : w.p.nu < A.ψ/10^8) :
    ∀ᶠ n : ℕ in atTop, Extra w cal A n := by
  unfold Extra
  apply (eventually_all_finite (Set.finite_Iic w.g)).mpr
  intro r _
  have p : -A.ψ/100 < -(10*band w r) := by
    unfold band
    linarith only [z,A.pp,Scales.at_most w r,last_small w r]
  exact tendsto_natCast_atTop_atTop.eventually (Repeat.power p cal.pos3.le)

end
end CoulombR12.Restore
