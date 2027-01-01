import CoulombR12.Retiming.Phase

/-! A measurable clock can use all observed dates without reading any phase variables. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type u} [Fintype V] [DecidableEq V] {a T C N : ℝ}
    {b : Frame V a T} {U : Frame.Pulses b C N}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

def SameDates (p q : V → RoughPin) := ∀ i, (p i).1 = (q i).1

structure Schedule (M : Finset V) where
  time : (V → RoughPin) → V → ℝ
  borel : Measurable time
  respect : ∀ p q, SameDates p q → time p = time q
  leave : ∀ p i, i ∉ M → time p i = (p i).1

namespace Schedule

def direct (M : Finset V) : Schedule M :=
  ⟨fun p i => (p i).1,measurable_pi_iff.mpr fun i => (measurable_pi_apply i).fst,
    fun _ _ e => funext e,fun _ _ _ => rfl⟩

def splice (A B : Schedule M) (i : V) : Schedule M where
  time p := update (A.time p) i (B.time p i)
  borel := measurable_update'.comp (A.borel.prodMk ((measurable_pi_apply i).comp B.borel))
  respect p q e := by rw [A.respect _ _ e,B.respect _ _ e]
  leave p j e := by
    by_cases a : j = i
    · subst j; rw [update_self,B.leave _ _ e]
    rw [update_of_ne a,A.leave _ _ e]

def pins (A : Schedule M) (p : V → RoughPin) (i : V) : RoughPin := (A.time p i,(p i).2)
def date (A : Schedule M) (b : Frame V a T) (p : V → RoughPin) (i : V) :=
  tick b (A.time p i)

omit [Fintype V] [DecidableEq V] in
lemma measurable (A : Schedule M) : Measurable A.pins :=
  measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp A.borel).prodMk
    (measurable_pi_apply i).snd

omit [Fintype V] [DecidableEq V] in
lemma fixed (A : Schedule M) (p : V → RoughPin) (e : i ∉ M) : A.pins p i = p i := by
  simp [pins,A.leave _ _ e]

omit [Fintype V] [DecidableEq V] in
lemma direct_pins (M : Finset V) (p : V → RoughPin) : (direct M).pins p = p := rfl

end Schedule

structure Free (U : Frame.Pulses b C N) (M : Finset V) : Prop where
  down : ∀ i ∈ M, 0 < b.G.dist b.root i
  weak : ∀ i ∈ M, b.ordinary U.H i

def EqualOff (M : Finset V) (p q : V → RoughPin) := ∀ i ∉ M, p i = q i

lemma Free.indep (d : Free U M) (e : EqualOff M p q) : U.forces p = U.forces q := by
  refine (roughIncident_inputs b.G b.tree b.root U.H U.F U.int U.meas).1 p q ?_
  intro i h m
  exact e i (fun t => d.weak i t h m)

def frame (U : Frame.Pulses b C N) (p : V → RoughPin) := b.change (U.forces p)

def row (U : Frame.Pulses b C N) (A : Schedule M) (p : V → RoughPin) (i : V) (t : ℝ) :=
  (frame U p).run (A.pins p) i t

lemma row_eq (d : Free U M) (A : Schedule M) (p : V → RoughPin) (i : V) :
    row U A p i = (frame U (A.pins p)).run (A.pins p) i := by
  have e := d.indep (p:=p) (q:=A.pins p) (fun j h => (A.fixed p h).symm)
  unfold row frame
  rw [e]

lemma row_meas (U : Frame.Pulses b C N) (A : Schedule M) (i : V)
    {t : (V → RoughPin) → Icc (-a) T} (mt : Measurable t) :
    Measurable fun p => row U A p i (t p) := by
  have hg := (roughIncident_inputs b.G b.tree b.root U.H U.F U.int U.meas).2.1
  exact b.B.pulse_flow_measurable (g:=fun p => (U.forces p).force i) (hg i)
    (fun p => (U.forces p).integrable i) measurable_const (measurable_subtypeVal.comp mt)
    (fun _ => b.reg.origin) (fun p => (t p).property)
    (rough_pulse_phase_measurable b.G b.tree b.root U.forces hg b.B b.reg.origin ∅ A.pins
      (fun _ => b.α) (fun y => (measurable_pi_apply y).comp A.measurable)
      (fun _ => measurable_const) i)

end
end CoulombR12.Retiming
