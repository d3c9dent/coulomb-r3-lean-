import CoulombR12.CutDetails.Budget
import CoulombR12.CutDetails.Paid

/-! Estimate for the retained vertices with separate thresholds for omission and cutting. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CutDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Restore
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

open FixedCoordinates (Prepared)
open Cuts (exponent)
variable {q₁ : ℝ} {i₀ j₀ : Fin n}

/-- Simultaneous upper bounds for the primitive, its feedback under
transport, and the diameter after absorption. The first two inequalities
retain the original box scale. -/
def Estimate (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (D Z v q C C₀ : ℝ) (k b r : ℕ)
    (P Q : GroupSystem n) (H : Full n) (V : Set H.verts) :=
  ∃ Y U : ℝ, keeps P Q V Y ∧
    (∃ y ∈ V, ∃ t ∈ common P Q, err P Q y t = Y) ∧
    (∀ z ∈ V, residual B P Q z.val U) ∧
    U ≤ (n:ℝ)^(20*((Pruning.cells B:ℝ)+1)*Scales.levels w (r+1)) *
      ((n:ℝ)^(-(1/2:ℝ))*(n:ℝ)^v + toll w B A n q + (n:ℝ)^(-last w r)*Y) ∧
    Y ≤ originCost w B Z k b *
      (2*(width D n+1)*U + ((2*w.g:ℕ)*C+C₀)*boxScaleP0 n v) ∧
    Y ≤ Cuts.diameter A n v q

theorem control (g : Duo w cal A Λ M K d D Z η k b c T V) (vp : η ≤ v)
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
    (qp : 0 < q₁) (qu : q₁ ≤ 1) (a₀ : Room w B A n)
    (limit : Cuts.Limit w cal A (finalCost w B Z k b C C₀) n)
    (b₀ : Boundary T B A c V (toll w B A n q₁)) (rt : Route H V x J₀)
    (cc : 0 ≤ C) (cp : 0 ≤ C₀) (cross : Bridges P Q c J₀ (C*boxScaleP0 n v))
    (hs : s ∈ common P Q) (zero : err P Q x s ≤ C₀*boxScaleP0 n v) :
    Estimate w B A D Z v q₁ C C₀ k b c.slot P Q H V := by
  obtain ⟨Y,a,h,y,hy,t,ht,eq⟩ := Restore.maximum T rt.home
  let U := fee w cal c.slot M η D (toll w B A n q₁) Y n
  have fp : 0 ≤ U := fee_nn w cal c.slot M η g.dp g.hn1 a b₀.side.nn
  have r (z : H.verts) (hz : z ∈ V) : residual B P Q z.val U := paid g hm a h b₀ hz
  have pos := (boxScaleP0_pos (d:=v) T.l.positive).le
  have q := g.reach fp r b₀.side.pin (mul_nonneg cc pos) rt cross hs zero y hy ht
  rw [eq,add_assoc,← mul_assoc,← add_mul] at q
  obtain ⟨price,u⟩ := sm c.slot g.inp.first.index
  have m : U ≤ (n:ℝ)^loss B w c.slot *
      baseError w c.slot v (toll w B A n q₁) Y n := by
    apply (paid_bound p g.inp.first.index tiny g.large hm g.dp g.hn1 price a b₀.side.nn).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add_left (add_le_add_left
      (Real.rpow_le_rpow_of_exponent_le g.hn1.le (add_le_add_right vp (-(1/2:ℝ)))) _) _
  refine ⟨Y,U,h,⟨y,hy,t,ht,eq⟩,r,?_,q,?_⟩
  · rw [← (RestorationDetails.radius v T.l.positive).1]
    exact m
  have lo := Cuts.start (v:=v) (A:=A) qp qu limit.n₁
  have m' := m.trans (fit_error g.hn1.le (pos.trans lo) a (gap p g.inp.first.index tiny).1
    (budget g.hn1.le (g.large.trans vp) qp qu a₀ limit.room c.slot))
  have p' : 0 ≤ 2*(width D n+1) := by positivity [width_nn g.dp g.hn1]
  refine le_trans ?_ (limit.result (g.large.trans vp) qp)
  apply Restoration.absorb a (pos.trans lo) u
  apply q.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [mul_assoc _ (fraction _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_left m' p')
    (mul_le_mul_of_nonneg_left lo (by positivity))

end
end CoulombR12.CutDetails
