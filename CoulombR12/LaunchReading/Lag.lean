import CoulombR12.LaunchReading.Visit

/-! An observation between one quarter and one half of a cell already costs the natural speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchReading
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}

open Window

def lower (cal : Calibration B) :=
  (1/2:ℝ)*(cell B.T B.L0/4)*Real.sqrt (2*ScatteredPair.low cal)

lemma low_pos (cal : Calibration B) : 0 < lower cal := by
  have h := zero_lt_one.trans_le cal.cq
  have i := (cell_spec B.hT B.hL0).1
  unfold lower ScatteredPair.low
  positivity

lemma separate (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (near : |t-s| ≤ Local.localTime F.base.L0)
    (x u v : R3) :
    (1/2:ℝ)*|t-s| * ‖u-v‖ ≤
      dist (F.toDensity.move s t (x,u)).1 (F.toDensity.move s t (x,v)).1 := by
  have h : Local.Bound (canonical F.toDensity) 0 T F.base.L0 :=
    fun t _ => F.base.hE_lip_global t
  have b := PhaseChain.leg (B:=canonical F.toDensity) (ordered:=true) hs ht
    (g:=fun _ => 0) integrableOn_zero
  have a := Local.chain_separates h b F.base.hL0 (by norm_num : (0:ℝ) ≤ 1/2)
    (by linarith only [Local.localTime_le F.base.hL0 near]) x u v
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at a
  simp only [F.toDensity.move_eq hs ht,dist_eq_norm]
  exact a

lemma cost_lag (d : Input cal₀ f β C₇ s H G)
    (ht : t ∈ Icc 0 T) (far : f.lag/4 ≤ |t-s|) (near : |t-s| ≤ f.lag/2)
    (k : Bool) :
    lower cal₀*f.Q ≤ ‖ScatteredPair.difference F e s t k‖ := by
  have hs : s ∈ Icc 0 T := Icc_subset_Icc_right d.actual.stop d.date
  have u : |t-s| ≤ Local.localTime F.base.L0 := by
    rw [d.cell] at near
    have l := cell_spec F.base.hT F.base.hL0
    linarith only [l.1,l.2.2,near]
  have l := (ScatteredPair.scale d).velocity_norm k
  unfold ScatteredPair.difference ScatteredPair.left ScatteredPair.right
  rw [←dist_eq_norm,(ScatteredPair.split ..).1,(ScatteredPair.split ..).2]
  refine le_trans ?_ (separate hs ht u _ _ _)
  rw [show ∀ x w : R3, x + (1/2:ℝ) • w - (x-(1/2:ℝ) • w) = w from
    fun x w => by module]
  rw [lower,←d.cell,mul_assoc (1/2*(f.lag/4))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left far (by norm_num)) l.1
    (by positivity [f.hQ]) (by positivity)

end
end CoulombR12.LaunchReading
