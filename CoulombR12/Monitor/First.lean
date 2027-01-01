import CoulombR12.Monitor.Bounds
import CoulombR12.Monitor.Cycles
import CoulombR12.Monitor.Ranks
import CoulombR12.Monitor.Encounters
import CoulombR12.Monitor.Launch

/-! The common first time is Borel and the event of attainment is
separate. A hit at the terminal date is counted, as are ties. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets}

open FirstEquality
open Stop (Gauge Detect Pairs asEdge fixed_pair)
variable {Q₀ : Free n → GroupSystem n} {e₀ : (x : Free n) → LocalEdge (Q₀ x)}
    {t₀ : Free n → ℝ} {ℓ : ℝ}


lemma read_at {X : Type} [MeasurableSpace X] {f : X → ℝ → Prop} {t : X → ℝ}
    (v : Detect T f) (m : Measurable t) (k : ∀ x, t x ∈ Icc 0 T) :
    Known (fun x => f x (t x)) := by
  obtain ⟨g,u,l⟩ := v
  exact (Known.le (measurable_const (a:=(0:ℝ))) (u.read _ m k)).congr
    fun x => (l _ _ (k x)).symm

namespace Survey
variable (h : Survey F u Q₀)
include h

def check (h : Survey F u Q₀) (r : Coordinates.Range) (D Z : ℝ) (Λ : Finset ℝ)
    (w : Targets) (x : Free n) :=
  fires F r u D Z Λ w h.hn (h.one x) x

lemma common (r : Coordinates.Range) (D Z : ℝ) (Λ : Finset ℝ) (hw : w.Valid) :
    Detect T (h.check r D Z Λ w) :=
  (h.crosses r D Z).either ((h.local_detect r).either ((h.loopHit r).either
    ((h.encounter Λ).either (h.launch_detect hw))))

lemma reaches {t : ℝ} (m : Stop.First (h.check r₁ D Z Λ w x) T t) :
    h.check r₁ D Z Λ w x t ↔ ∃ s ∈ Icc 0 T, h.check r₁ D Z Λ w x s := by
  refine ⟨fun a => ⟨t,m.mem,a⟩,?_⟩
  rintro ⟨s,u,v⟩
  rcases m.hit with rfl|z
  · exact (u.2.eq_or_lt.elim (fun a => a ▸ v) (fun l => (m.before _ ⟨u.1,l⟩ v).elim))
  exact z

structure Record (h : Survey F u Q₀) (r : Coordinates.Range) (D Z : ℝ)
    (Λ : Finset ℝ) (w : Targets) where
  date : Free n → ℝ
  meas : Measurable date
  first : ∀ x, Stop.First (h.check r D Z Λ w x) T (date x)
  detected : Known fun x => h.check r D Z Λ w x (date x)

theorem record_exists (r : Coordinates.Range) (D Z : ℝ) (Λ : Finset ℝ)
    (hw : w.Valid) : Nonempty (h.Record r D Z Λ w) := by
  have v := h.common r D Z Λ hw
  obtain ⟨t,m,k⟩ := v.first F.origin.2
  exact ⟨t,m,k,read_at v m fun x => (k x).mem⟩

omit h
namespace Record
variable {h : Survey F u Q₀} (R : h.Record r₁ D Z Λ w)

def hit (R : h.Record r₁ D Z Λ w) (x : Free n) := h.check r₁ D Z Λ w x (R.date x)
def bad (R : h.Record r₁ D Z Λ w) := {x | R.hit x}
theorem bad_meas : MeasurableSet R.bad := R.detected
theorem iff_hit : R.hit x ↔ ∃ s ∈ Icc 0 T, h.check r₁ D Z Λ w x s :=
  h.reaches (R.first x)
theorem mem (x : Free n) : R.date x ∈ Icc 0 (Q₀ x).t₁ := h.mem x (R.first x).mem
def prefixAt (R : h.Record r₁ D Z Λ w) (x : Free n) :=
  (h.setup x).slice (R.mem x)
theorem isOrbit (x : Free n) :
    Strong.IsOrbit F.extended x.val (R.date x) (R.prefixAt x) :=
  (h.setup x).orbit (R.mem x) (h.orbit x)
theorem attained (x : Free n) :
    fires (P:=R.prefixAt x) F r₁ u D Z Λ w h.hn (h.one x) x (R.date x) ↔ R.hit x :=
  (h.setup x).previous (R.mem x) le_rfl
theorem stopped (init : Initial.clean F r₁ u b x.val) (floor : Scales.Floor r₁ b) :
    Stopped (P:=R.prefixAt x) F r₁ u D Z Λ w h.hn (h.one x) x :=
  to_stop (h.orbit x) (h.setup x) (R.mem x)
    (first_pos (init _ _ (h.orbit x)) floor (R.first x)) (R.first x)

end Record
end Survey
end
end CoulombR12.Monitor
