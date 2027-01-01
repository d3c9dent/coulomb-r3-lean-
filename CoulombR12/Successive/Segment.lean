import CoulombR12.Successive.Clock

/-! Transfer from a common measured entry, including one bridge cell of uncertainty. -/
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

include r₁ r₂ pr move in
lemma same_clock (α : Orientation q₀) (use : Set (Ed q₀)) (j : Ed q₀) (ht : v₁ j = v₂ j) :
    atEdge α use v₁ (scene q₀ i v₁ t₀ U Y₀) j =
      atEdge α use v₂ (scene q₀ i v₂ t₀ U Y₀) j := by
  unfold atEdge
  split
  next h =>
    have k : j.val ∈ q₀.order.R.edgeSet := h.1
    rw [α.names] at k
    exact (stable_anchors r₁ r₂ pr move).2 _ _ k
  exact ht

include r₁ r₂ pr move a₁ a₂ in
lemma distance (j : Ed q₀) (ht : v₁ j = v₂ j) (eq : y₁.1 j = y₂.1 j) :
    let s := atEdge α use v₁ (scene q₀ i v₁ t₀ U Y₀) j
    let u := ‖Restoration.segment P (α.child j) (α.father j) s - Restoration.segment Q (α.child j) (α.father j) s‖
    u ≤ 2*boxScaleP0 n v ∧ (j.val ∈ q₀.order.forest.edgeSet → u = 0) := by
  intro s u
  have p := boxScaleP0_pos (d:=v) (show 0 < (n:ℝ) by
    obtain ⟨_,hn,_⟩ := r₁.pay
    exact_mod_cast (show 0 < n by omega))
  by_cases f : j.val ∈ q₀.order.forest.edgeSet
  · have d := ((a₁.kept j f).symm.trans eq).trans (a₂.kept j f)
    rw [datum_eq,datum_eq,←same_clock r₁ r₂ pr move α use j ht] at d
    have z : u = 0 := norm_sub_eq_zero_iff.mpr d
    exact ⟨z.trans_le (by positivity),fun _ => z⟩
  have k : ¬paired q₀ j := fun a => f (r₁.kept j a)
  have b := cell_near p (((a₁.free j f).symm.trans (congrArg (TreeVolume.cell _) eq)).trans (a₂.free j f))
  rw [truth,truth,←ht] at b
  refine ⟨?_,fun e => (f e).elim⟩
  unfold u s atEdge
  rw [ite_eq_right (fun e => k e.1)]
  exact b

lemma uncast {i j : Fin n} (m : -2 ≤ s) :
    distE P Q i j (pin s) ≤ 4*‖Restoration.segment P i j s - Restoration.segment Q i j s‖ := by
  have a := Restore.backwards_two m (history P (pin s) i - history P (pin s) j)
    (history Q (pin s) i - history Q (pin s) j)
  unfold distE dy dw Restoration.dx Restoration.dv
  rw [sub_sub_sub_comm (P.x ..),sub_sub_sub_comm (P.v ..)]
  exact a

end
end CoulombR12.Successive
