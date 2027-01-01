import CoulombR12.Integrals.UseCoarse

/-! A relative translation at any projected time is recovered exactly from the two time-zero states. -/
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

def tick (b : Frame V a T) (t : ℝ) : Icc (-a) T :=
  projIcc (-a) T (b.reg.origin.1.trans b.reg.origin.2) t

lemma tick_eq (b : Frame V a T) {t : ℝ} (m : t ∈ Icc (-a) T) :
    (tick b t).val = t := by simp [tick,projIcc_of_mem _ m]

def point (b : Frame V a T) (i : V) (s t : Icc (-a) T) (z : PhasePoint) :=
  (b.B.flow s.property (b.g.integrable i)).atPhase z t

def zero (b : Frame V a T) : Icc (-a) T := ⟨0,b.reg.origin⟩

lemma travel (b : Frame V a T) (i : V) (r s t : Icc (-a) T) (z : PhasePoint) :
    point b i s t (point b i r s z) = point b i r t z :=
  b.B.flow_restart r.property s.property t.property _ _

lemma same (b : Frame V a T) (i : V) (s : Icc (-a) T) (z : PhasePoint) :
    point b i s s z = z :=
  (b.B.flow s.property _).initial s.property _

lemma preserve (b : Frame V a T) (i : V) (s t : Icc (-a) T) :
    MeasurePreserving (point b i s t) volume volume :=
  b.B.flow_measurePreserving s.property t.property (b.g.integrable i) b.reg.sym

lemma enter (e : b.edge x y) (p : V → RoughPin) :
    b.initial p y = point b y (tick b (p y).1) (zero b)
      (b.run p x (tick b (p y).1) + (p y).2) := by
  obtain ⟨m,rfl⟩ := e
  unfold Frame.initial
  rw [RoughRootedForest.vertexPhase_parent]
  simp only [Frame.forest,roughArrayForest,Finset.notMem_empty,ite_false,dite_eq_left m]
  rfl

lemma origin (b : Frame V a T) (p : V → RoughPin) (x : V)
    (h : ¬ 0 < b.G.dist b.root x) : b.initial p x = b.α x := by
  unfold Frame.initial
  rw [RoughRootedForest.vertexPhase_parent]
  simp only [Frame.forest,roughArrayForest,Finset.notMem_empty,ite_false,dite_eq_right h]

lemma offset (e : b.edge x y) (p : V → RoughPin) :
    b.run p y (tick b (p y).1) - b.run p x (tick b (p y).1) = (p y).2 := by
  change point b y (zero b) (tick b (p y).1) (b.initial p y) - _ = _
  rw [enter e,travel,same,add_sub_cancel_left]

lemma run_eq (b : Frame V a T) (a : b.initial p x = b.initial q x) :
    b.run p x = b.run q x := by
  funext t
  change (b.B.flow b.reg.origin _).atPhase (b.initial p x) t =
    (b.B.flow b.reg.origin _).atPhase (b.initial q x) t
  rw [a]

end
end CoulombR12.Retiming
