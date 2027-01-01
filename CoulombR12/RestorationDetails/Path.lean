import CoulombR12.RestorationDetails.Time
import CoulombR12.RestorationDetails.Segments

/-! From a primitive based at zero to comparison along a simple route with all crossing errors. -/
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

open Restoration (length stepTime)

/-- Keep the factor T in the cost of each route. -/
def multiplier (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ) :=
  Real.exp (rate B*((w.variation Z k b+2*w.g+2)*B.T))

lemma shorter (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ) :
    multiplier w B Z k b ≤ originCost w B Z k b := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (rate_nn _)
  linarith only [B.hT_le_one,mul_le_mul_of_nonneg_left B.hT_le_one (Nat.cast_nonneg (α:=ℝ) w.g)]

variable (h : Duo w cal A Λ M K d D Z η k b c T V)
include h
theorem path (p : 0 ≤ M₀) (r : ∀ z ∈ V, ∀ t ∈ common P Q, ‖resid B P Q z.val 0 t‖ ≤ M₀) (st : fixed P Q c V)
    (cc : 0 ≤ C) {J : SimpleGraph H.verts} (rt : Route H V x J)
    (cross : Bridges P Q c J C) (hs : s ∈ common P Q) (zero : err P Q x s ≤ X)
    (y : H.verts) (hy : y ∈ V) (hu : u₀ ∈ common P Q) :
    err P Q y u₀ ≤ multiplier w B Z k b *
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
  have u := travel_time T h.fit hs hu (fun i => (f i).val) τ m
    (k:=W.length) (fun i hi => r _ (keep i hi)) (fun i hi => h.landing (keep i hi.le) (keep _ hi) (a i hi))
    (fun _ _ => le_rfl)
  have e : f W.length = y := W.getVert_length
  rw [e] at u
  have m0 : 0 ≤ ∑ i ∈ Finset.range W.length, m i := Finset.sum_nonneg
    (by intro i _; unfold m distE; positivity)
  apply u.trans
  refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (elapsed h hs hu f s₁ a keep) (rate_nn B))) ?_ ?_ (Real.exp_pos _).le
  · linarith only [z,bound,mul_le_mul_of_nonneg_right ns p]
  · exact add_nonneg (add_nonneg (phase_nn ..) (by positivity)) m0

end
end CoulombR12.RestorationDetails
