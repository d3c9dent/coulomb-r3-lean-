import CoulombR12.RepeatHit.Tested

/-! The second physical visit implies the projected launch test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatHit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}
open CommonPath (Tracks Fits step factor limit)
open Comparison (error)
open TreeVolume (here)
variable {X₁ X₂ : ℝ → PhasePoint} {b₀ : RoughPin} {o : Fin n}
    {c : ℝ} {γ : H.verts} {R : ℝ}

variable {r₁ : Comparison.Check F S c₀ d₁ D₁ 0 n}
    (h₁ : Tracks U o (step F w l) X₁)
    (h₂ : Tracks U i (factor F w 1) X₂)
    (mB : B ∈ U)
    (scale : Size F w l n)
    (cp : 0 ≤ C)

variable (verify : Tested F S w A C r₁ m₁ B i j o)
    (shot : Shot B i j o b₀)

include verify scale h₁ mB shot in
lemma reaches (ht : t ∈ Icc 0 B.t₁) :
    dist (F.toDensity.move b₀.1 t (Probe.origin X₁ 0 b₀.1 b₀.2.2)) (history B t j) ≤
      error n :=
  (free verify.free shot.1 ht (reset (h₁.2 _ mB _ shot.1) shot.2.1
    shot.2.2.1 scale.one)).trans scale.travel

include verify scale h₁ h₂ mB cp shot in
theorem admits :
    Fork.launch b₀ ∈ (r₁.gate m₁).admitted X₁ 0 (fun t => (X₂ t).1)
      (limit F w C) (VelocityTest.lag n) (hit n) := by
  have st := shot.1
  have base := reaches h₁ mB scale verify shot (left_mem_Icc.mpr verify.span.1)
  have ss : b₀.1 ∈ Icc 0 T := ⟨st.1,st.2.trans verify.span.2⟩
  have vel := reaches h₁ mB scale verify shot st
  rw [F.toDensity.move_self ss] at vel
  obtain ⟨t,b,h,p⟩ := shot.2.2.2
  refine ⟨B.t₁,approved h₁ h₂ mB scale verify,st,?_,?_,t,b,h,?_⟩
  · rw [dist_eq_norm] at vel
    have z := (norm_le_norm_sub_add _ _).trans (add_le_add vel (verify.speed _ st))
    have u : error n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos scale.one (by norm_num)
    change ‖(Probe.origin X₁ 0 b₀.1 b₀.2.2).2‖ ≤ _
    exact (norm_snd_le _).trans (z.trans (by unfold limit;linarith [F.pos]))
  · exact (r₁.initial_phase m₁ verify.core base) (mem_closedBall_self
      (Real.rpow_nonneg (by positivity) _))
  have v := reaches h₁ mB scale verify shot b
  rw [Prod.dist_eq] at v
  have z := (h₂.2 _ mB _ b).trans (scale.allowed (by
    have a : factor F w 1 ≤ step F w l := CommonPath.step_mono F w (Nat.zero_le l)
    linarith))
  rw [Prod.dist_eq] at z
  have a₁ := p.trans ((small_here scale.one).trans (small_error scale.one))
  refine (dist_triangle _ (B.x j t) _).trans ((add_le_add (max_le_iff.mp v).1
    ((dist_triangle _ (B.x i t) _).trans (add_le_add a₁
      ((dist_comm ..).trans_le (max_le_iff.mp z).1)))).trans ?_)
  linarith only [scale.small]

end
end CoulombR12.RepeatHit
