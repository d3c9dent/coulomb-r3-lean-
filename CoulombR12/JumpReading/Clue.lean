import CoulombR12.JumpReading.Signal

/-! The corrected velocity in parent-and-displacement coordinates for either kind of pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpReading
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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
open CoreEstimate (Journey drift Input price speedCost heightCost)
open MarkPins (child Forecast enlarged)
open Returns
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)} {J J₁ : Set PhasePoint}
    {R₁ R₂ R₃ ρ τ ψ ξ σ : ℝ} {x y : PhasePoint} {cal₀ : Calibration F.base}
    {d : Input cal₀ f β C₇ s H G} {m : Journey F cal₀ f C₇ β G s b t K}

open KeplerVolume (state clock)
variable {k : Bool} {h₁ : ℝ}

def source (F : FlowData a T) (s : ℝ) (x y : PhasePoint) (W : R3) :=
  F.toDensity.move s 0 (x.1,x.2+(1/2:ℝ) • y.2+(-(1/2:ℝ)) • W)

def Clue (F : FlowData a T) (J : Set PhasePoint) (s N q p R C : ℝ) (x y : PhasePoint) :=
  ∃ k : Bool, let d := PinDensity.duration T (radius N q/q) k s
    ∃ K : KeplerSolution, K.N = N ∧ s ∈ Icc 0 K.T ∧ s+d ∈ Icc 0 K.T ∧
      state K s = y ∧ ‖K.z (s+d)-d • K.v (s+d)‖ ≤ p ∧ ‖K.v (s+d)‖ ≤ C*q ∧
      Seen F J R s (source F s x y (K.v (s+d))) (K.v (s+d))

lemma equal (e : LocalEdge P) (s : ℝ) :
    source F s (history P s e.left) (history P s e.right-history P s e.left) (-W) =
      lift F s (SignedFlight.first P e s W) := by
  unfold source lift
  apply congrArg
  apply Prod.ext
  · rfl
  change P.v e.left s+(1/2:ℝ) • (P.v e.right s-P.v e.left s)+(-(1/2:ℝ)) • -W =
    P.v e.left s+(1/2:ℝ) • (W-(P.v e.left s-P.v e.right s))
  module

lemma clue (d : Input cal₀ f β C₇ s H G) (m : Journey F cal₀ f C₇ β G s b t K)
    (mid : b ∈ Icc 0 P.t₁) (width : H = radius P.N q/q)
    (date : b = s+PinDensity.duration T H k s)
    (x₀ : x = history P s e.left) (y₀ : y = history P s e.right-history P s e.left)
    (pin : heightCost cal₀ C₇ * Real.log P.N * f.p ≤ p)
    (speed : speedCost cal₀ β * f.Q ≤ C*q)
    (hit : Seen F J R s (lift F s (SignedFlight.first P e s (K.v b))) (-K.v b)) :
    Clue F J s P.N q p R C x y := by
  have sub : Icc 0 P.t₁ ⊆ Icc 0 T := Icc_subset_Icc_right d.actual.stop
  have l : Icc 0 P.t₁ ⊆ Icc 0 K.T := Icc_subset_Icc_right (d.actual.stop.trans_eq m.total.symm)
  subst x y
  refine ⟨k,?_⟩
  dsimp only
  rw [←width,←date]
  refine ⟨SignedFlight.reverse K,m.count,l d.date,l mid,?_,?_,?_,?_⟩
  · apply Prod.ext
    · change -K.z s = P.x e.right s-P.x e.left s
      rw [m.anchor,neg_sub]
    change -K.v s = P.v e.right s-P.v e.left s
    rw [m.speed,GroupSystem.vRel,neg_sub]
  · change ‖-K.z b-PinDensity.duration T H k s • -K.v b‖ ≤ p
    rw [show PinDensity.duration T H k s = b-s by rw [date,add_sub_cancel_left],smul_neg,
      neg_sub_neg,norm_sub_rev]
    exact m.intercept.trans pin
  · change ‖-K.v b‖ ≤ C*q
    rw [norm_neg]
    exact (m.limit _ (sub mid)).trans speed
  change Seen F J R s (source F s _ _ (-K.v b)) (-K.v b)
  rw [equal]
  exact hit

end
end CoulombR12.JumpReading
