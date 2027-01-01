import CoulombR12.Units.Physical
import CoulombR12.Units.Flights

/-! Physical units in the mean-field theorem. The small parameter is halved
before applying the normalized estimate. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section4.MeanField (Evolution)
open CoulombR3.Section4.Units (Clock phase frame scaled cancel undo phase_inverse phase_apply
  density_law reverse_law)
namespace Units
open Returns
variable {T S b s t r R d η k : ℝ} {P : Density T} {Q : Density S}

open CoulombR3.Section4.Units (third divide_clock scaled_cancel Regular)
open CoulombR3.Section4.Main (iid SolvesA)
variable {a : ℝ}

def Estimates (P : Density T) (ht : T ≤ 1) : Prop :=
  ∃ (a : ℝ) (ha : 0 < a) (hat : a ≤ T), ∀ ε : ℝ, 0 < ε → ε < 1/12 →
    Rates.Input (⟨P,ha,hat,ht⟩ : FlowData a T) ε

/-- No smallness or unit conventions enter the conclusions. -/
def Result (I : C11.Datum) (P : Density T) : Prop :=
  (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid I.p n, SolvesA x) ∧
  ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
    Main.Dynamics I.p P Φ ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/12 → Conclusions I.p P.f hΦ T ε

theorem transfer (I : C11.Datum) (e : P.f 0 = I.p) (h : Clock b T S)
    (eq : Q.f = scaled b P.f) (ht : S ≤ 1) (input : Estimates Q ht) : Result I P := by
  obtain ⟨a,ha,hat,inp⟩ := input
  let G : FlowData a S := ⟨Q,ha,hat,ht⟩
  have v := ofFlow_valid G Q rfl rfl
  have inv : P.f = scaled b⁻¹ Q.f := by rw [eq,scaled_cancel h.pos]
  have w := frame_valid v h.inverse inv
  have reg {n : ℕ} (np : 0 < (n:ℝ)) := of_flow_regular G np
  refine ⟨Main.almost_sure_motion I,_,(frame (ofFlow G) h.inverse).joint,Physical.dynamics I w h.start e,?_⟩
  intro ε ep sm
  have p := half_pos ep
  have l := half_lt_self ep
  have x := (joined G Q rfl p (l.trans sm) (inp _ p (l.trans sm))).2
  refine Physical.conclusions w h.start.le e
    (fun np => regular_frame v h.inverse (reg (by exact_mod_cast np))) ?_
    (outcome v h.inverse reg l x)
  intro p p1 p3 n np
  have n' : 0 < (n:ℝ) := by exact_mod_cast np
  exact (integral_domination v h.inverse n' (zero_lt_one.trans_le p1)
    (reg n') (Main.peak_mem G np p1 p3)).1

theorem admissible_any_time (I : C11.Datum) (P : Density T)
    (e : P.f 0 = I.p) (tp : 0 < T)
    (budget : (∫ t in Icc 0 T, t*P.D₀ t) < 1/16) : Result I P := by
  let a := max 1 T
  have ap : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have h := divide_clock tp ap
  let Q := rescale P h
  have b := (clock_budget P h).trans_lt budget
  obtain ⟨l,hl,hlt,bud⟩ := Window.eventually_budget Q h.stop b
  refine transfer I e h (Q:=Q) rfl ((div_le_one ap).mpr (le_max_right ..))
    ⟨l,hl,hlt,?_⟩
  exact fun _ ep _ => Rates.small _ ep bud

end Units
end
end CoulombR12
