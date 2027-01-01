import CoulombR12.Successive.Segment

/-! Fixed decoded pins determine the translations in either rooted orientation. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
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

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t₀ U Y₀ Q)
variable (pr : Proper q₀.order)

variable (a₁ : Related α root use v₁ (scene q₀ i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁)
    (a₂ : Related α root use v₂ (scene q₀ i v₂ t₀ U Y₀) (boxScaleP0 n v) Q y₂)
    (move : Moved q₀ U v₁ v₂)

lemma reorient (α : Orientation q₀) (j : Ed q₀) (eq : j.val = s(x,y)) :
    ‖Restoration.segment P x y s - Restoration.segment Q x y s‖ =
      ‖Restoration.segment P (α.child j) (α.father j) s -
        Restoration.segment Q (α.child j) (α.father j) s‖ := by
  rcases Sym2.eq_iff.mp (eq.symm.trans (α.names j)) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,TreeVolume.reverse P,TreeVolume.reverse Q,neg_sub_neg,norm_sub_rev]

include r₁ r₂ pr move a₁ a₂ in
lemma fixed (bar : A.Tbar ≤ 1) (fit : Fits α use v₁ (scene q₀ i v₁ t₀ U Y₀))
    (j : Ed q₀) (name : j.val = s(x,y)) (ht : v₁ j = v₂ j) (eq : y₁.1 j = y₂.1 j) :
    let c := scene q₀ i v₁ t₀ U Y₀
    let s := activeTime c x y
    s ∈ common P Q ∧ distE P Q x y s ≤ 8*boxScaleP0 n v ∧
    (c.forest.Adj x y → dy P Q x y s = 0 ∧ dw P Q x y s = 0) := by
  intro c s
  have u := clock_range r₁ bar α use j
  have u' := clock_range r₂ bar α use j
  rw [←same_clock r₁ r₂ pr move α use j ht] at u'
  unfold s
  rw [←reading r₁ fit j name]
  have a := uncast (P:=P) (Q:=Q) (i:=x.val) (j:=y.val) u.1
  rw [reorient (x:=x) (y:=y) α j name] at a
  obtain ⟨r,b⟩ := distance r₁ r₂ pr a₁ a₂ move j ht eq
  have pos : 0 ≤ duration P Q := le_min r₁.physical_copy.nn r₂.physical_copy.nn
  refine ⟨⟨le_max_right ..,max_le (le_min u.2 u'.2) pos⟩,?_,?_⟩
  · exact a.trans ((mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring))
  intro e
  have f : j.val ∈ q₀.order.forest.edgeSet := by rw [name]; exact e
  rw [b f,mul_zero,distE] at a
  exact ⟨norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans a),
    norm_le_zero_iff.mp ((le_add_of_nonneg_left (norm_nonneg _)).trans a)⟩

include r₁ r₂ pr move a₁ a₂ in
lemma root_start (rx : q₀.order.z root = root)
    (eq : ‖y₁.2-y₂.2‖ ≤ C₀*boxScaleP0 n v) :
    Starts P Q root n v (2*C₀) := by
  have a := (stable_anchors r₁ r₂ pr move).1 root rx
  have h := r₂.fits root
  rw [←a] at h
  rw [a₁.root,a₂.root,←a,Prod.norm_def] at eq
  refine ⟨_,⟨le_max_right ..,le_min (r₁.fits root) h⟩,?_⟩
  rw [err,mul_assoc,two_mul]
  exact add_le_add ((le_max_left ..).trans eq) ((le_max_right ..).trans eq)

end
end CoulombR12.Successive
