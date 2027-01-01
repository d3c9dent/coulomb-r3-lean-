import CoulombR12.RestorationDetails.Path
import CoulombR12.RestorationDetails.Scale

/-! Primitive and diameter bounds, including the term for a simultaneous cut. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RestorationDetails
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

variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

/-- Both inequalities for the very same pair of histories, before and after
absorption. L is zero in the uncut restoration. -/
theorem comparison (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
    (b₀ : Side T B A c V η L) (rt : Route H V x J₀)
    (x₀ : 0 ≤ P₀) (a₀ : R η n + L ≤ (n:ℝ)^(-last w c.slot)*P₀)
    (cc : 0 ≤ C) (cross : Bridges P Q c J₀ (C*P₀))
    (hs : s ∈ common P Q) (zero : err P Q x s ≤ C₀*P₀) :
    ∃ Y U : ℝ, keeps P Q V Y ∧
      (∃ y ∈ V, ∃ t ∈ common P Q, err P Q y t = Y) ∧
      (∀ z ∈ V, residual B P Q z.val U) ∧
      U ≤ (n:ℝ)^(20*((Pruning.cells B:ℝ)+1)*Scales.levels w (c.slot+1)) *
        ((n:ℝ)^(-(1/2:ℝ))*(n:ℝ)^η + L + (n:ℝ)^(-last w c.slot)*Y) ∧
      Y ≤ multiplier w B Z k b *
        (2*(width D n+1)*U + ((2*w.g:ℕ)*C+C₀)*P₀) ∧
      Y ≤ (1+2*multiplier w B Z k b*((2*w.g:ℕ)*C+C₀))*P₀ := by
  obtain ⟨Y,a,h,y,hy,t,ht,eq⟩ := Restore.maximum T rt.home
  let U := fee w cal c.slot M η D L Y n
  have fp : 0 ≤ U := fee_nn w cal c.slot M η g.dp g.hn1 a b₀.nn
  have r (z : H.verts) (hz : z ∈ V) : residual B P Q z.val U := g.paid hm a h b₀ hz
  have q := path g fp (fun z hz => r z hz 0 ⟨le_rfl,T.ha⟩) b₀.pin
    (mul_nonneg cc x₀) rt cross hs zero y hy ht
  rw [eq,add_assoc,← mul_assoc,← add_mul] at q
  obtain ⟨price,u⟩ := sm c.slot g.inp.first.index
  have m := paid_bound p g.inp.first.index tiny g.large hm g.dp g.hn1 price a b₀.nn
  refine ⟨Y,U,h,⟨y,hy,t,ht,eq⟩,r,?_,q,?_⟩
  · rw [← (radius η T.l.positive).1]
    exact m
  have m' := m.trans (fit_error g.hn1.le x₀ a (gap p g.inp.first.index tiny).1 a₀)
  have p' : 0 ≤ 2*(width D n+1) := by positivity [width_nn g.dp g.hn1]
  have s' := mul_le_mul_of_nonneg_right (shorter w B Z k b)
    (mul_nonneg p' (show 0 ≤ fraction (last w c.slot/6) n by unfold fraction; positivity))
  apply Restoration.absorb a x₀ (s'.trans u)
  refine q.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (Real.exp_pos _).le)
  rw [mul_assoc _ (fraction _ _)]
  exact mul_le_mul_of_nonneg_left m' p'

end
end CoulombR12.RestorationDetails
