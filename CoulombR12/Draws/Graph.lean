import CoulombR12.Draws.Book

/-! Signal, cap and enlarged graph mass at the actual stopping time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Draws
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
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

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}

open TreeVolume (project)
open FirstEquality (forget project_core project_meas)
open Chords (clock)
open scoped CoulombR12.Volume
variable {E : Set (State n × Pins.Times n)} {R : Set (State n × Times q₀)}
    {z₁ : State n} {V : Set (Pins.Times n)}


open FirstEquality (Paths Fixed Known fixed_edge fixed_label)
open Passages.Angles (centre impact duration angle)
open Passages.Individual (signal magnitude Isolated)
variable {X Y₁ : Type} [MeasurableSpace X] [MeasurableSpace Y₁]
    {P₀ : X → GroupSystem n} {e : (x : X) → LocalEdge (P₀ x)}
    {c₁ : ∀ x, (P₀ x).cls = fun _ => 0} {t₀ u₀ : X → ℝ}

open FirstEquality (clampAt clamp_mem clamp_on)
namespace Book
variable (s : Book F A P₀)
include s

lemma setup (x : X) : Graph.Setup (P₀ x) :=
  ⟨(s.read.flow x).zero,by rw [(s.read.flow x).size]; exact_mod_cast s.read.hn⟩

lemma mag (i j : Fin n) :
    Measurable fun x => magnitude F.base (P₀ x) i j (P₀ x).t₁ := by
  let τ (x : X) (t : ℝ) := clampAt 0 (P₀ x).t₁ t
  have k (x t) : τ x t ∈ Icc 0 (P₀ x).t₁ := clamp_mem (s.read.nn x) _
  apply Monitor.maximum_read (g:=fun x t => ‖Individual.g F.base (P₀ x) i j (τ x t)‖)
  · intro x
    exact (continuousOn_bulkRemainderIntegral (s.orbit x) i {j}).norm.comp_continuous
      (f:=τ x) (by unfold τ clampAt; fun_prop) (k x)
  · intro t
    exact (Monitor.Measured.primitive (V:=F.base) s.read rfl i {j}
      (s.read.clamped (measurable_const (a:=t))) (fun x => k x t)).norm
  · intro x
    obtain ⟨t,u,e⟩ := (Individual.size (s.orbit x) i j (s.read.nn x) le_rfl).1
    exact ⟨t,by unfold τ; rw [clamp_on u]; exact e⟩
  exact fun x t => (Individual.size (s.orbit x) i j (s.read.nn x) le_rfl).2 _ (k x t)

lemma read_signal (v : Fixed e) :
    Measurable fun x => signal F.base (e x) (P₀ x).t₁ := by
  obtain ⟨i,j,l,r⟩ := v
  simp only [signal,l,r]
  exact (s.mag i j).add (s.mag j i)

lemma isolated (v : Fixed e) (ε : ℝ) : Known fun x => Isolated F.base (e x) ε :=
  Known.le (s.read_signal v) (measurable_const.mul (s.read.scale_init v))

lemma budget (v : Fixed e) (ψ : ℝ) : Measurable fun x => Graph.budget F.base ψ (e x) :=
  (s.read.number.pow_const _).div (s.read.scale_init v)

lemma real (v : Fixed e) :
    Measurable fun x => Graph.realMass F.base A (e x) (P₀ x).t₁ := by
  simp only [fun x => (s.setup x).real_end]
  exact s.mass v

lemma raised (v : Fixed e) : Measurable fun x => Graph.raised F.base A (e x) (P₀ x).t₁ := by
  have w := s.real v
  have a := s.read.scale_init v
  have b := s.read_signal v
  have n := s.read.number
  have f : Measurable fun x => Graph.gain F.base A (e x) (P₀ x).t₁ := by
    unfold Graph.gain Graph.factor Graph.lamp Graph.ceiling
    exact Measurable.ite (measurableSet_le a (n.pow_const _))
      (measurable_const.add ((measurable_const.max (measurable_const.min
        (((measurable_const.mul b).div (measurable_const.mul a)).sub measurable_const))).mul
          (((n.pow_const (1/7:ℝ)).min a.inv).sub (measurable_const (a:=(1:ℝ)))))) measurable_const
  have c : Measurable fun x => Graph.toll (P₀ x).N (e x).initialScale A.κ A.a :=
    Measurable.ite (measurableSet_le a (n.pow_const _)) measurable_const measurable_const
  exact w.max ((n.pow c.neg).min (f.mul w))

lemma total (v : Fixed e) : Measurable fun x => Graph.total F.base A (e x) (P₀ x).t₁ :=
  Measurable.ite (s.mark v A.ψ) (s.budget v A.ψ) (s.raised v)

lemma enlarged (v : Fixed e) : Known fun x => Graph.enlarged F.base A (e x) (P₀ x).t₁ :=
  (s.mark v A.ψ).neg.both (Known.lt (s.real v) (s.total v))

end Book

end
end CoulombR12.Draws
