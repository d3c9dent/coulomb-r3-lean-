import CoulombR12.Restore.Assemble
import CoulombR12.Restore.Reach

/-! Signed measurement convention and the lower time bound from the admitted pin law. -/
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

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment castPin backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

open Restoration (ReadSame Pinned read_root pin_from_rows)

lemma backwards_two {s : ℝ} (m : -2 ≤ s) (x y : PhasePoint) :
    ‖x.1-y.1‖ + ‖x.2-y.2‖ ≤ 4*‖castPin s x - castPin s y‖ := by
  let r := castPin s x - castPin s y
  have a : ‖r.1‖ ≤ ‖r‖ := le_max_left ..
  have b : ‖r.2‖ ≤ ‖r‖ := le_max_right ..
  have t : |min s 0| ≤ 2 := abs_le.mpr ⟨le_min m (by norm_num),(min_le_right ..).trans (by norm_num)⟩
  let d := min s 0 • (x.2-y.2)
  have v : ‖d‖ ≤ 2*‖x.2-y.2‖ := by
    unfold d
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right t (norm_nonneg _)
  have e : x.1-y.1 = r.1 - d := by
    simp only [d,r,castPin,Prod.fst_sub,smul_sub]
    abel
  change ‖x.2-y.2‖ ≤ _ at b
  have p := (norm_sub_le ..).trans (add_le_add a v)
  rw [← e] at p
  linarith

lemma uncast {J : SimpleGraph H.verts}
    (vis : ∀ x y, J.Adj x y → -2 ≤ c.t s(x.val,y.val)) (p : Close P Q J c C) : Bridges P Q c J (4*C) := by
  intro x y m q
  let t := c.t s(x.val,y.val)
  have l : -2 ≤ t := vis x y m
  have z := (backwards_two l (history P (pin t) x-history P (pin t) y)
    (history Q (pin t) x-history Q (pin t) y)).trans
    (mul_le_mul_of_nonneg_left (p x y m q) (by norm_num))
  have vx : dw P Q x y (pin t) = P.vRel x y (pin t) - Q.vRel x y (pin t) := by
    unfold dw dv GroupSystem.vRel; abel
  change ‖dy P Q x y (pin t)‖ + ‖dw P Q x y (pin t)‖ ≤ _
  rw [edge_eq,vx]
  exact z

theorem visible (bar : A.Tbar ≤ 1)
    (x₁ : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (f : Response.Record w F.base A M K d Z k b r hn hc q t ρ U Y₀ o)
    (i) (hi : i ∈ H.edgeSet) : -2 ≤ t i := by
  obtain ⟨J,τ,_,_,_,_,_,v,_,_,look⟩ := f.time.dates
  rcases look i hi with l|(l|l)
  case inr.inl => exact l.ge
  case inr.inr =>
    exact (show (-2:ℝ) ≤ -1 by norm_num).trans ((neg_le_neg ((min_le_left ..).trans bar)).trans l.1)
  rw [l]
  by_cases a : Extraction.block F.base A w J.slot (labels hn hc i)
  · rw [Dates.anchor v hi a]
    norm_num
  have b := (Dates.reading x₁.data v hi a).time
  exact (show (-2:ℝ) ≤ -1 by norm_num).trans ((neg_le_neg ((min_le_left ..).trans bar)).trans b.1)

end
end CoulombR12.Restore
