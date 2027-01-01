import CoulombR12.ComparisonVisit.Observation

/-! All three cases feeding the same switch estimate: a physical visit, an independent hit, or a hit of the comparison on the corresponding side. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ComparisonVisit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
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
open LaunchReading
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

def Trigger (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ)
    (f : Profile P e.left e.right) (s r D : ℝ) : Prop :=
  LaunchReading.Test F f s r ∨ observation F e s f.lag (allowance F cal β C₇*(r+D))

theorem read_any (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (hit : Trigger F cal₀ β C₇ f s r D) :
    ∃ k, Seen F e s f.lag (charge F cal₀ β C₇*(2*(r+D)+pulse f))
      (allowance F cal₀ β C₇*(r+D)) k :=
  hit.elim (LaunchReading.read u xp d) (direct u xp d)

theorem same_side (h : v ∈ uIcc s t) (ne : 0 < |v-s|) :
    ScatteredPair.side s v = ScatteredPair.side s t := by
  unfold ScatteredPair.side
  rcases le_total s t with st|ts
  · rw [uIcc_of_le st] at h
    rw [decide_eq_true st,decide_eq_true h.1]
  rw [uIcc_of_ge ts] at h
  have m : v < s := lt_of_le_of_ne h.2 (sub_ne_zero.mp (abs_pos.mp ne))
  rw [decide_eq_false m.not_ge,decide_eq_false (h.1.trans_lt m).not_ge]

theorem real_hit (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (ht : t ∈ Icc 0 P.t₁) (far : f.lag/3 ≤ |t-s|) (hit : P.r e.left e.right t ≤ r) :
    observation F e s f.lag (ScatteredPair.price F cal₀ β C₇*(r+D)) := by
  obtain ⟨⟨v,hv,l,vt,b⟩,_⟩ := ScatteredPair.lemma_jump_i u xp d ht far hit
  exact ⟨v,vt,l,by rw [same_side hv ((by positivity [f.law.lp] : 0 < f.lag/4).trans_le l)];exact b⟩

end
end CoulombR12.ComparisonVisit
