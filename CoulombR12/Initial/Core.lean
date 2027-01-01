import CoulombR12.Initial.Integrated
import CoulombR12.Initial.Events

/-! The launch test uses one additional compact layer. Its radius is
fixed before the sample is drawn. Only the law at time zero occurs. -/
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
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable (F) (S : Threshold W (law F.extended))

theorem initial_eq : F.extended.f 0 = F.f 0 := F.f_eq F.origin

theorem iid_eq (n : ℕ) : samples F.extended (Fin n) = CoulombR3.Section4.Main.iid (F.f 0) n := by
  unfold samples
  rw [initial_eq]

theorem initial_ball : tsupport (F.extended.f 0) ⊆ closedBall 0 F.c₀ := by
  rw [initial_eq]
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans (F.support 0 F.origin w hw)

theorem initial_compact : HasCompactSupport (F.extended.f 0) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (initial_ball F)

def inner (n : ℕ) := S.core (F.extended.f 0) n
def outer (c : ℝ) (n : ℕ) := S.layer (F.extended.f 0) n c 1

theorem inner_compact (n : ℕ) : IsCompact (inner F S n) :=
  S.compact_core (initial_compact F) n

theorem inner_bound (n : ℕ) : inner F S n ⊆ closedBall 0 F.c₀ :=
  fun _ e => initial_ball F e.1

theorem outer_eq (c : ℝ) (n : ℕ) : outer F S c n = tube (inner F S n) (c*S.s n) := by
  simp only [outer,inner,Threshold.layer,Nat.cast_one,one_mul]

theorem outer_range (p : 0 < c) (n : ℕ) : LaunchTest.Range (outer F S c n) (F.c₀+c) := by
  refine ⟨(S.compact_layer (initial_compact F) n c 1).isClosed,by linarith [F.hc₀],?_⟩
  rw [outer_eq]
  rintro z ⟨w,e,t⟩
  rw [← dist_zero_right,add_comm]
  exact (dist_triangle z w 0).trans (add_le_add
    (t.trans (mul_le_of_le_one_right p.le (S.bound n))) (inner_bound F S n e))

theorem ready_layers :
    ∃ c : ℝ, 0 < c ∧ ∀ n, Buffered S c n (inner F S n) := by
  obtain ⟨c,cp,h⟩ := layer_buffer S (initial_compact F) 1
  refine ⟨c,cp,fun n => ?_⟩
  simpa only [Threshold.start_layer,inner] using h n 0 Nat.zero_lt_one

theorem probe_fits (p : 0 < c) :
    ∀ᶠ n : ℕ in atTop, LaunchTest.buffer (inner F S n) (outer F S c n) (probe n) := by
  filter_upwards [S.beats zero_le_one (show (0:ℝ) < 0.499 by norm_num) (100/c)] with n h
  rw [outer_eq]
  rw [Real.rpow_one,div_mul_eq_mul_div,div_le_iff₀ p,mul_comm (S.s n)] at h
  exact fun z e _ t => ⟨z,e,t.trans h⟩

theorem all_inner : High F.extended (fun n y => ∀ i, y i ∈ inner F S n) := by
  let : IsProbabilityMeasure (phaseDensity (F.extended.f 0)) := probability _
  have aux : High F.extended (fun n y => y ∉ S.bad n → ∀ i, y i ∈ inner F S n) := by
    apply (Decay.unit (show (0:ℝ) < 1 by norm_num)).mono
    exact Eventually.of_forall fun n =>
      (ae_iff.mp (original_support (p:=F.extended.f 0) (F.extended.hf_meas 0) S n)).le.trans bot_le
  exact ((mass S).both aux).mono (Eventually.of_forall fun _ _ e => e.2 e.1)
end
end CoulombR12.Initial
