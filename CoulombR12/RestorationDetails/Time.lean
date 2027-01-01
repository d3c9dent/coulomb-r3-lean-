import CoulombR12.Restore.Diameter

/-! Both endpoint gaps and the changes from paired anchors cost at most T apiece. -/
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

open Restoration (stepTime length reach_time change_cost duration_cost)
variable {s₀ : ℝ}
lemma elapsed (g : Duo w cal A Λ M K d D Z η k b c T V)
    (a : s₀ ∈ common P Q) (hu : u₀ ∈ common P Q)
    (f : ℕ → H.verts) {l : ℕ} (s : InjOn f (Iic l))
    (p : ∀ i < l, H.Adj (f i) (f (i+1))) (keep : ∀ i ≤ l, f i ∈ V) :
    let τ := fun j => activeTime c (f j) (f (j+1))
    (∑ i ∈ Finset.range l, length s₀ τ i) + |u₀-stepTime s₀ τ l| ≤
      (w.variation Z k b + 2*w.g + 2)*B.T := by
  intro τ
  have al : 0 ≤ B.T := T.ha.trans g.fit
  have sep {x y : ℝ} (m : x ∈ common P Q) (q : y ∈ common P Q) : |y-x| ≤ B.T :=
    abs_le.mpr (by constructor <;> linarith only [m.1, q.1, m.2.trans g.fit, q.2.trans g.fit])
  have land (i) (hi : i < l) : τ i ∈ common P Q :=
    g.landing (keep i hi.le) (keep _ hi) (p i hi)
  have endpt := sep (reach_time a land (le_refl l)) hu
  let t := fun i => pin (c.t s((f i).val,(f (i+1)).val))
  have v : pathVar l t ≤ w.variation Z k b * B.T :=
    g.tracks l (fun i => (f i).val) (fun _ hi _ hj q => s hi hj (Subtype.ext q)) p
  have d := count_trail s (edges c.R) (fun i => |τ i - t i|) al
    (fun i hi => sep (g.stamp (keep i hi.le) (keep _ hi) (p i hi)) (g.landing (keep i hi.le) (keep _ hi) (p i hi))) (fun i _ q => by
      have n : ¬ c.R.Adj (f i) (f (i+1)) := fun e => q (edges_iff.mpr e)
      simp [τ,activeTime,n,t])
  have q : (∑ i ∈ Finset.range l, |τ i-t i|) ≤ (w.g:ℝ)*B.T :=
    d.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g.pair_budget) al)
  have u := (change_cost l τ t).trans (add_le_add v (mul_le_mul_of_nonneg_left q (by norm_num)))
  by_cases l0 : 0 < l
  · exact (add_le_add ((duration_cost l s₀ τ).trans (add_le_add (sep a (land 0 l0)) u))
      endpt).trans_eq (by ring)
  have a₀ : 0 ≤ pathVar l t := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have z : (∑ i ∈ Finset.range l, length s₀ τ i) = 0 := by
    rw [show l = 0 by omega,Finset.range_zero,Finset.sum_empty]
  rw [z]
  linarith only [endpt,a₀.trans v,al,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.g) al]

end
end CoulombR12.RestorationDetails
