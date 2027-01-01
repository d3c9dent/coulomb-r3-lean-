import CoulombR12.SingleAnchor.Boundary

/-! With the main pin and one absolute initialization fixed, both paths agree to the required accuracy on each common prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

open Coordinates.Range (Scene Order Branch)
open Restoration (phase_nn fraction)
variable {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n} {V : Set H.verts}
    {x y z : H.verts} {c : Scene H} {ε K η β χ : ℝ}
    (g : Duo w cal A Λ M K d D Z η k b c T V)
    (large : 3 ≤ width D n)
    (h : x ∈ ({y,z} : Set H.verts))
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related)
open Volume (paired tagged Realizes)
open Reduction.Blocks (embedEdge)
open FirstEquality (power)
attribute [local instance high] Replay.liveEq
variable {F : FlowData a σ} {cal₀ : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L₁ : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Measured.Ready F w cal₀ A Λ d M ε D Z v 2 k b n J₁)
    (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₂ 0 a₀.F a₀.S Q)
    (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)
variable (lim : Limit F w cal₀ A Λ d M ε D Z v χ n)
open Seeds (graphOf internal)
variable {ρ : ℝ} (name : j.val = s(x,y)) (mem : j ∈ internal a₀)
    (sp : IntervalRemaining.Upper F A a₀ hn hc (label a₀.q j) χ)
    (sp' : IntervalRemaining.Upper F A a₀ hn hc' (label a₀.q j) χ)
    (off : ¬Volume.paired a₀.q j)
    (ht : v₁ j = v₂ j) (hv : y₁.1 j = y₂.1 j)

def radius (F : FlowData a σ) (w : Coordinates.Range) (Z : ℝ) (k b : ℕ) (n : ℕ) (χ : ℝ) :=
  finalCost w F.base Z k (buffer w b) 8 4 * boxScaleP0 n χ

include r₀ r₁ r₂ a₁ a₂ lim name mem sp sp' off ht hv in
theorem single
    (l : z₁ ∈ closedBall (history P 0 x) (boxScaleP0 n v))
    (r : z₁ ∈ closedBall (history Q 0 x) (boxScaleP0 n v)) :
    keeps P Q ({x,y} : Set H.verts) (radius F w Z k b n χ) := by
  obtain ⟨_,_,_,h,f⟩ := r₁.pay
  obtain ⟨_,_,_,h',f'⟩ := r₂.pay
  have g := assemble_on (stronger r₀ lim) h h' f f' (dates name off ht hv)
  let c := scene a₀.q a₀.i v₁ 0 a₀.F a₀.S
  let S := ({x,y} : Set H.verts)
  have eq (i : H.verts) (u : i ∈ S) (l : H.verts) (m : l ∈ S) (e : a₀.q.tree.Adj i l) :=
    fixed r₁ r₂ a₁ a₂ r₀.regular.reg.bar (fun _ h₀ => h₀.elim)
      j off (name.trans (two u m e.ne).symm) ht hv
  have side : Side (h.twin h') F.base A c S χ 0 := by
    refine ⟨le_rfl,fun _ u _ m e => (eq _ u _ m (a₀.sub e)).2.2 e,
      fun i u l m e => Or.inl ⟨boundary r₀ r₁ lim name mem sp i u l m e,
        boundary r₀ r₂ lim name mem sp' i u l m e⟩,?_⟩
    -- A prescribed deletion leaving the pair belongs to the internal graph.
    -- Its weight is controlled by sparsity on both histories.
    intro i _ l hl e
    change a₀.q.order.π.middle = some s(i,l) at e
    rw [a₀.middle] at e
    obtain ⟨g₀,m,q⟩ := Option.map_eq_some_iff.mp e
    have adj : a₀.J.Adj i l := by
      obtain ⟨_,_,_,_,_,pp,_⟩ := r₁
      have u : Ordering.SeedInfo w F.base A β k _ _ a₀.J a₀.cut := pp
      have d : embedEdge a₀.J g₀ ∈ a₀.J.edgeSet := by
        have h₀ := u.pr g₀ m
        induction g₀ using Sym2.inductionOn with | _ i l => exact h₀
      rw [q] at d
      exact d
    have J : s(i.val,l.val) ∈ (graphOf a₀).edgeSet :=
      ⟨i,l,adj,rfl,rfl⟩
    have ne : s(i.val,l.val) ≠ label a₀.q j := by
      rw [label,name]
      change s(i.val,l.val) ≠ s(x.val,y.val)
      intro t
      apply hl
      rcases Sym2.eq_iff.mp t with a|a
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext a.2))
      exact Set.mem_insert_iff.mpr (.inl (Subtype.ext a.2))
    left
    unfold Light
    rw [r₁.physical_copy.size,r₂.physical_copy.size]
    exact ⟨sp.small _ J ne,sp'.small _ J ne⟩
  have lo : boxScaleP0 n v ≤ boxScaleP0 n χ := by
    unfold boxScaleP0
    have b₀ : v ≤ χ := by linarith only [lim.vp,lim.small]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le g.hn1.le
      (by linarith only [b₀])) (by positivity)
  have cross : Restoration.Bridges P Q c (Successive.sectionTree a₀.q.tree S)
      (8*boxScaleP0 n χ) := by
    intro i l e no
    have u := (eq _ e.2.1 _ e.2.2 e.1).2.1
    change distE P Q i l (Restoration.activeTime c i l) ≤ _ at u
    have n₁ : ¬c.R.Adj i l := fun h => no (g.legal.sub h)
    rw [Restoration.activeTime,ite_eq_right n₁] at u
    exact u.trans (mul_le_mul_of_nonneg_left lo (by norm_num))
  have zero := balls g.hn1.le lim.small l r
  have st : Restoration.R χ n ≤ boxScaleP0 n χ := by
    rw [Restoration.R,boxScaleP0,←Real.rpow_add (h.twin h').l.positive]
    exact Real.rpow_le_rpow_of_exponent_le g.hn1.le (by linarith only [lim.vp,lim.small])
  exact g.diameter r₀.scales r₀.regular.data.scale r₀.M₁ r₀.small side (linked name)
    (boxScaleP0_pos (h.twin h').l.positive).le (fit_box g.hn1.le g.large le_rfl _)
    (by norm_num) cross (show 0 ∈ common P Q from ⟨le_rfl,(h.twin h').ha⟩)
    (zero.trans (mul_le_mul_of_nonneg_left st (by norm_num)))

end
end CoulombR12.SingleAnchor
