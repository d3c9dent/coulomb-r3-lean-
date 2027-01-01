import CoulombR12.Initial.Events

/-! Time-zero values on an arbitrary orbit. The endpoint of the
physical orbit can be positive. The entire initial pulse is included. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

open Passages.Individual
variable {P : GroupSystem n} {e f : LocalEdge P} {r₀ : Graph.Settings}

theorem zero_pulse (s d I : ℝ) (f : ℝ → ℝ) (hd : 0 < d) (hi : 0 ≤ I) :
    (pulseTimeMeasure s d I f).real (Iic 0) = I := by
  have empty : Iic (0:ℝ) ∩ Ioc 0 s = ∅ :=
    eq_empty_of_forall_notMem fun _ h => h.2.1.not_ge h.1
  have sub : Iic (0:ℝ) ∩ Icc (-d) 0 = Icc (-d) 0 :=
    inter_eq_self_of_subset_right fun _ h => h.2
  rw [Measure.real,pulseTimeMeasure,add_apply,smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic,sub,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,empty,Real.volume_Icc]
  simp [← ENNReal.ofReal_mul (by positivity : 0 ≤ I/d),div_mul_cancel₀ _ hd.ne',
    ENNReal.toReal_ofReal hi]

theorem physical_value (B : IntervalBackground) (u : Graph.Settings)
    (h : Graph.Setup P) (reg : Start.Regular (original B) (Start.snap P)) (e : LocalEdge P) :
    wt e B.T u.Tbar u.A 0 =
      Start.W (original B) P.N u.A (Start.snap P) s(e.left,e.right) := by
  have hn := h.n₃
  have l := Real.log_pos (show 1 < P.N by linarith)
  have ap := u.ap
  have n := P.hN
  rw [Start.weight_eq reg,wt,LocalEdge.omega,GroupSystem.pulseWeightMeasure,
    Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact congrArg ((u.A * Real.log P.N)⁻¹ * ·)
    (zero_pulse _ _ _ _ (Start.span_pos u.tp (by linarith) reg e) (by positivity))

theorem signal_zero (B : VlasovBackground) (e : LocalEdge P) : signal B e 0 = 0 := by
  simp [signal,magnitude]

theorem secondary_zero (h : Graph.Setup P) (e : LocalEdge P) (hp : 0 < d) : again e d 0 = 0 :=
  ((trace h.h0 e).crop (left_mem_Icc.mpr (h.h0 ▸ P.ht))).zero_of_early hp

theorem no_raise (B : VlasovBackground) (u : Graph.Settings) (h : Graph.Setup P)
    (e : LocalEdge P) :
    Graph.raised B u e 0 = Graph.realMass B u e 0 := by
  have p := mul_pos u.ep (h.pos e)
  rw [Graph.raised,Graph.gain,signal_zero,Graph.factor_one p (half_pos p).le,Graph.boost_one]

theorem no_enlargement (B : VlasovBackground) (u : Graph.Settings)
    (h : Graph.Setup P) (e : LocalEdge P) : ¬Graph.enlarged B u e 0 := by
  rintro ⟨a,b⟩
  rw [Graph.total,ite_eq_right a,no_raise B u h] at b
  exact lt_irrefl _ b
end
end CoulombR12.Initial
