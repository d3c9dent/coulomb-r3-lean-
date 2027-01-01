import CoulombR12.BlockCost.Sum

/-! At a lower grid point near the true maximum the physical pair gives the exact joint test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockHistory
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

open JumpTest (Scale Event)
open PinDensity (nearby scaleP)
open BlockVolume (Index date date_mem)
open BlockCost (Band Price step expense due launchSet)
variable {h μ : ℝ} (pair : paired a₀.q j)
    (sz : Scale A τ ξ μ ρ) (fees : JumpScale.Fees F w cal (JumpTest.center cal M) τ n)
    (room : PinDensity.Capacity F (nearby F S n) A.Tbar (JumpTest.cap cal w) M τ n)
    (light : PinDensity.Light w cal A τ n)
    (vp : 0 ≤ v) (margin : 2*ρ+8*τ+10*θ ≤ ξ+δ) (ru : ρ+τ ≤ 1/12)
    (pr : Price F (JumpTest.cap cal w) A.Tbar n τ)
    (band : Band n q h ξ) (ev : Event F.base A τ ξ μ ρ z.e)
    (box : z.e.initialScale ∈ Icc q (2*q))
    (top : primary z.e ∈ Icc h (2*h))

def Witness (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (n : ℕ) (s q h τ ρ : ℝ) :=
  {x : PhasePoint × PhasePoint | JumpReading.Clue F (nearby F S n) s n q
    (scaleP n q h * (n:ℝ)^τ) (wide n ρ q) (JumpTest.cap cal w) x.1 x.2}

include band box top in
lemma narrow {f₁ : Profile (obs.paths z.x) z.e.left z.e.right}
    (m : CoreEstimate.Match cal f₁) :
    step (obs.paths z.x).N q h ≤ 4*f₁.h := by
  have u := box
  have v := top
  rw [←m.speed] at u
  rw [←JumpTest.height m] at v
  have p := JumpReading.dyadic (obs.paths z.x).hN band.qp band.hp u v
  rw [←f₁.relations.1] at p
  rw [BlockCost.step,Profile.h,←mul_div_assoc,div_le_div_iff₀ band.qp f₁.hQ]
  have a := mul_le_mul (show scaleP (obs.paths z.x).N q h ≤ 2*f₁.p by linarith [p.1])
    u.2 f₁.hQ.le (by positivity [f₁.p_pos])
  exact a.trans_eq (by ring)

include info pay bills sz fees ev box top band in
theorem observe :
    ∃ i : Index σ (step n q h), let r := date σ (step n q h) i
      r ∈ Icc 0 (obs.paths z.x).t₁ ∧
      (history (obs.paths z.x) r z.e.left,
        history (obs.paths z.x) r z.e.right-history (obs.paths z.x) r z.e.left) ∈
        Witness F S w cal n r q h τ ρ := by
  have a := pay.opt.prep
  have sample := Admission.sample a.term a.delta (fun x => (pay.survey.post x).1) z.ok
  have u := sample.data
  have ph := Restore.actual sample
  have c := bills (obs.first z.x) (obs.good z.x).start a.delta a.term
  obtain ⟨f,m⟩ := CoreEstimate.match_of (u.cert _ (u.marks _ ev.mark))
  have p := band.pos (zero_lt_one.trans_le info.sizes.nn)
  obtain ⟨i,l,b₁⟩ := BlockVolume.select (T:=σ) ⟨f.htau.1,f.htau.2.trans u.stop⟩ p
  let r₀ := date σ (step n q h) i
  have x : r₀ ∈ Icc 0 (obs.paths z.x).t₁ :=
    ⟨(date_mem (show 0 ≤ σ from F.base.hT.le) p i).1,l.trans f.htau.2⟩
  have k := narrow z band box top m
  rw [u.size] at k
  have t := JumpTest.close (M:=M) m x ((b₁.trans k).trans
    (mul_le_mul_of_nonneg_right (by linarith [info.ready.M₁] : 4 ≤ M+3) f.h_pos.le))
  have ran := info.ready.bounds sample _ _ z.e.property.2.2 _ x
  have d := (JumpTest.obtain_report u sz ev ph c fees
    (S:=S) (fun i => by rw [obs.initial];exact (info.init _ _).2)
    m band.qp band.hp box top x t ran).2
  rw [JumpScale.Report,u.size] at d
  exact ⟨i,x,d⟩

end
end CoulombR12.BlockHistory
