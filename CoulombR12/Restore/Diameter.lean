import CoulombR12.Restore.Absorb

/-! Estimate the maximum on a retained component and absorb its entire feedback term. -/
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

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

namespace Duo
variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

theorem diameter (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
    (b₀ : Side T B A c V η L) (rt : Route H V x J₀)
    (x₀ : 0 ≤ P₀) (a₀ : R η n + L ≤ (n:ℝ)^(-last w c.slot)*P₀)
    (cc : 0 ≤ C) (cross : Bridges P Q c J₀ (C*P₀))
    (hs : s ∈ common P Q) (zero : err P Q x s ≤ C₀*P₀) :
    keeps P Q V (finalCost w B Z k b C C₀ * P₀) := by
  obtain ⟨Y,a,h,y,hy,t,ht,eq⟩ := maximum T rt.home
  have fp := fee_nn w cal c.slot M η g.dp g.hn1 a b₀.nn
  have r := g.reach fp (fun z hz => g.paid hm a h b₀ hz) b₀.pin
    (mul_nonneg cc x₀) rt cross hs zero y hy ht
  rw [eq] at r
  obtain ⟨price,u⟩ := sm c.slot g.inp.first.index
  have m := (paid_bound p g.inp.first.index tiny g.large hm g.dp g.hn1 price a b₀.nn).trans
    (fit_error g.hn1.le x₀ a (gap p g.inp.first.index tiny).1 a₀)
  have z := mul_le_mul_of_nonneg_left m (show 0 ≤ 2*(width D n+1) by positivity [width_nn g.dp g.hn1])
  suffices q : Y ≤ finalCost w B Z k b C C₀ * P₀ from
    fun i hi t ht => (h i hi t ht).trans q
  apply Restoration.absorb (C:=((2*w.g:ℕ):ℝ)*C+C₀) a x₀ u
  apply r.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [z]

end Duo

end
end CoulombR12.Restore
