import CoulombR12.CrudeMark.Data

/-! Distant forecast information from the true incoming flights at the measured pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CrudeMark
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
open TreeVolume (project pack)
open Marks (wide)
open ForceGap (price)
open PairTree (amount)
open CoulombR3.Section2.Background
variable {N q q₀ B₁ ξ : ℝ}
    (z : Entry obs ε η k a₀) (atM : AtMark z j)
    (out : ¬paired a₀.q j)
    (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (bills : ForceGap.Uniform F w A τ n)
    {t₁ : Pins.Times n}
    (ht : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc z.x))
    (rel : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
      (project a₀.q t₁) (boxScaleP0 n v) y₁)

variable (fit : within F w cal A M τ n)

include info pay atM out ht sh rel in
lemma center :
    ‖((0:R3),(y₁.1 j).2) - (history (obs.paths z.x) (pin (project a₀.q t₁ j)) z.e.right -
      history (obs.paths z.x) (pin (project a₀.q t₁ j)) z.e.left)‖ ≤
        cal.C*(1+M)*Passages.radius n (L.speed j) := by
  have mj := (Finset.mem_filter.mp atM.2.2.has).1
  have side := PairTree.ends z atM.1 (PairTree.named z atM) mj
  have h := (Data.impact info.ready.toFrame (data z info pay ht sh rel)
    (PairTree.tag z atM) out).2
  rw [point,side.1,side.2] at h
  rw [rel.kept j (IntervalTree.forest mj atM.1),TreeVolume.datum,ite_eq_right
    (fun x => out x.1),TreeVolume.truth,Restoration.segment,side.1,side.2]
  rw [Prod.norm_def,Prod.fst_sub,zero_sub,norm_neg]
  refine max_le h ?_
  simp only [Restoration.castPin,Prod.snd_sub,sub_self,norm_zero]
  exact (norm_nonneg _).trans h

include info pay atM out ht sh rel fit bills in
lemma echo :
    MarkPins.Echo F (J₁ ∩ Initial.inner F S n) n A.ψ (L.speed j)
      (wide n (price A τ) (L.speed j)) (pin (project a₀.q t₁ j)) y₁.2 (0,(y₁.1 j).2) := by
  let P := obs.paths z.x
  have r := data z info pay ht sh rel
  have tag := PairTree.tag z atM
  have t := (Data.time r tag out).2
  have sc := Data.scale info.ready.toFrame r tag
  have p := pay.opt.prep
  have a := Admission.sample p.term p.delta (fun x => (pay.survey.post x).1) z.ok
  have act := Restore.actual a
  have c := bills (obs.first z.x) (obs.good z.x).start p.delta p.term
  have g := a.data.test.marked_bound atM.2.1
  have qp := speed z atM sh
  have h := ForceGap.compare act c g.2 (by positivity [A.pp]) sc.pos sc.top
    ((mul_le_mul_of_nonneg_right qp measureReal_nonneg).trans g.1)
    (i:=z.e.left) (l:=z.e.right) (Or.inl ⟨rfl,rfl⟩) t
  have h' := ForceGap.compare act c g.2 (by positivity [A.pp]) sc.pos sc.top
    ((mul_le_mul_of_nonneg_right qp measureReal_nonneg).trans g.1)
    (i:=z.e.right) (l:=z.e.left) (Or.inr ⟨rfl,rfl⟩) t
  have e := a.data.size
  rw [e] at h h'
  have m : Marks.mark F.base (obs.paths z.x).N A.ψ (history P 0 z.e.left) (history P 0 z.e.right) := atM.2.1
  rw [parent z atM rel]
  rw [e] at m
  change L.speed j ≤ Marks.speed (obs.paths z.x).N (history P 0 z.e.left) (history P 0 z.e.right) at qp
  rw [e] at qp
  have u : pin (project a₀.q t₁ j) ∈ Icc 0 σ := ⟨t.1,t.2.trans act.stop⟩
  refine ⟨u,_,?_,_,?_,(Initial.flip_mark F.base _ _ _ _).mp m,?_,?_,?_⟩
  · exact r.initial _
  · exact r.initial _
  · rw [Initial.flip_speed]
    exact qp
  · have f := fit _ sc.pos
    have k := center z atM out info pay ht sh rel
    exact MarkPins.approx u h h' k f
  rw [dist_self]
  exact (Marks.wide_pos (zero_lt_one.trans_le sc.large) sc.pos).le

end
end CoulombR12.CrudeMark
