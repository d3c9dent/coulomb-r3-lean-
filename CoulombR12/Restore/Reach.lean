import CoulombR12.Restore.Duration
import CoulombR12.Restore.Side

/-! Propagation over a rooted retained component with an optional initial phase error. -/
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

def originCost (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ) :=
  Real.exp (rate B*(1 + w.variation Z k b * B.T + 2*w.g + 1))

structure Route (H : Full n) (V : Set H.verts) (x : H.verts) (J : SimpleGraph H.verts) : Prop where
  home : x ∈ V
  sub : J ≤ H.coe
  inside : ∀ i j, J.Adj i j → i ∈ V
  con : ∀ y ∈ V, J.Reachable x y

lemma maximum (T : Twin P Q) (hx : x ∈ V) :
    ∃ Y : ℝ, 0 ≤ Y ∧ keeps P Q V Y ∧ ∃ y ∈ V, ∃ t ∈ common P Q, err P Q y t = Y := by
  have q (y : H.verts) : ∃ t ∈ common P Q, ∀ r ∈ common P Q, err P Q y r ≤ err P Q y t := by
    obtain ⟨t,h,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr T.ha) (err_c T y)
    exact ⟨t,h,fun _ a => m a⟩
  choose τ a m using q
  let F := Finset.univ.filter (fun i => i ∈ V)
  obtain ⟨y,h,p⟩ := Finset.exists_max_image F (fun y => err P Q y.val (τ y))
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  exact ⟨_,phase_nn P Q y (τ y),fun z g u hu =>
    (m z u hu).trans (p z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)),
    y,(Finset.mem_filter.mp h).2,_,a y,rfl⟩

namespace Duo
variable (h : Duo w cal A Λ M K d D Z η k b c T V)
include h

theorem reach (p : 0 ≤ M₀) (r : ∀ z ∈ V, residual B P Q z.val M₀) (st : fixed P Q c V)
    (cc : 0 ≤ C) {J : SimpleGraph H.verts} (rt : Route H V x J)
    (cross : Bridges P Q c J C) (hs : s ∈ common P Q) (zero : err P Q x s ≤ X)
    (y : H.verts) (hy : y ∈ V) (hu : u₀ ∈ common P Q) :
    err P Q y u₀ ≤ originCost w B Z k b *
      (2*(width D n+1)*M₀+(2*w.g:ℕ)*C+X) := by
  obtain ⟨_,sub,inside,con⟩ := rt
  obtain ⟨W,path⟩ := (con y hy).exists_isPath
  let f : ℕ → H.verts := W.getVert
  let τ := fun i => activeTime c (f i) (f (i+1))
  let m := fun i => distE P Q (f i) (f (i+1)) (τ i)
  have s₁ : InjOn f (Iic W.length) := path.getVert_injOn
  have j (i) (hi : i < W.length) : J.Adj (f i) (f (i+1)) := W.adj_getVert_succ hi
  have a (i) (hi : i < W.length) : H.Adj (f i) (f (i+1)) := sub (j i hi)
  have n : W.length ≤ (edges H.coe).card := by
    rw [← Finset.card_range W.length]
    exact Finset.card_le_card_of_injOn (linkAt f)
      (fun i hi => edges_iff.mpr (a i (Finset.mem_range.mp hi))) (no_repeat s₁)
  have ns := (Nat.cast_le (α:=ℝ) |>.mpr n).trans h.size
  have keep (i) (hi : i ≤ W.length) : f i ∈ V := by
    rcases hi.eq_or_lt with e|e
    · simpa only [e,f,Walk.getVert_length] using hy
    exact inside _ _ (j i e)
  have clear (i) (hi : i < W.length) (l : c.forest.Adj (f i) (f (i+1))) : m i = 0 := by
    obtain ⟨a,b⟩ := st _ (keep i hi.le) _ (keep (i+1) hi) l
    simp [m,τ,distE,a,b]
  have each (i) (hi : i < W.length) : m i ≤ C := by
    by_cases l : c.forest.Adj (f i) (f (i+1))
    · exact (clear i hi l).trans_le cc
    have nq : ¬ c.R.Adj (f i) (f (i+1)) := fun q => l (h.legal.sub q)
    simpa only [m,τ,activeTime,ite_eq_right nq] using cross _ _ (j i hi) l
  have cp := count_trail s₁ c.π.omitted m cc each (fun i hi n =>
    clear i hi (not_not.mp fun q => n (deleted_bill (c:=c) (j₁:=s(f i,f (i+1))) (a i hi) q)))
  have bound := cp.trans (mul_le_mul_of_nonneg_right h.legal.erased.size cc)
  have z : err P Q (f 0) s ≤ X := by simpa only [f,Walk.getVert_zero] using zero
  have u := Restore.travel T h.fit p hs hu (fun i => (f i).val) τ m
    (fun i hi => r _ (keep i hi)) z (fun i hi => h.landing (keep i hi.le) (keep _ hi) (a i hi))
    (fun _ _ => le_rfl) (h.time_cost hs f s₁ a keep) bound
  have e : f W.length = y := W.getVert_length
  rw [e] at u
  exact u.trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left ns _) (by norm_num)) p)
    _) _) (Real.exp_pos _).le)

end Duo

end
end CoulombR12.Restore
