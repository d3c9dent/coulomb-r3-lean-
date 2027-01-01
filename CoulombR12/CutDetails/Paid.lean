import CoulombR12.CutDetails.Rows

/-! Apply the angular and slow or fast pair alternatives without enlarging the cut exponent. -/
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

variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

theorem paid (hm : 1 ≤ M) (a : 0 ≤ Y) (h : keeps P Q V Y)
    (b₀ : Boundary T B A c V L) (i : x ∈ V) :
    residual B P Q x.val (fee w cal c.slot M η D L Y n) := by
  intro s hs u hu
  by_cases one : ∃ y ∈ V, Live c x y
  · obtain ⟨y,j,r⟩ := one
    have e := alone g a h b₀ i r
    have e' := alone g a h b₀ j (Restoration.live_symm r)
    have m : H.Adj x y := g.inc r.1
    have l := row_nn w η (band w c.slot) a g.dp g.hn1 b₀.side.nn
    apply le_trans _ (le_max_right ..)
    by_cases f : c.R.Adj x y
    · apply le_trans _ (le_max_right ..)
      have u₁ := g.inp.first.data
      have u₂ := g.inp.second.data
      obtain ⟨⟨tag,p⟩,tag',q⟩ := g.pairs x y f
      rw [T.l.size] at p
      rw [T.r.size] at q
      obtain ⟨v,v'⟩ := b₀.side.pin x i y j r.1
      exact joint (T:=T) g.cur g.fit m.ne (u₁.cert _ (u₁.marks _ tag))
        (u₂.cert _ (u₂.marks _ tag')) (by unfold Extraction.level; positivity) p q
        (Real.rpow_pos_of_pos T.l.positive _) l a (h y j) e e' (g.landing i j m) v v' s hs u hu
    apply le_trans _ (le_max_left ..)
    obtain ⟨v,v'⟩ := away b₀.side.pin i j r.1 f
    obtain ⟨all,tail₁⟩ := (g.moment i j r.1 f).2 r
    exact angular T g.fit (Insertion.constant_nn cal hm) l a (h x i) (h y j) m.ne
      e e' (g.stamp i j m) v v' all tail₁ s hs u hu
  exact (solo g a h b₀ i (fun y hy z => one ⟨y,hy,z⟩) s hs u hu).trans (le_max_left ..)


end
end CoulombR12.CutDetails
