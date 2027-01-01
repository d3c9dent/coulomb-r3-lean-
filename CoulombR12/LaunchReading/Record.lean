import CoulombR12.LaunchReading.Ticket
import CoulombR12.ScatteringPin.Outer
import CoulombR12.JumpReading.Reading

/-! Agreement of the measured true pair, including undoing shear and reversing the edge orientation. -/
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

open TreeVolume (pre)
variable {Y : RoughPin}

lemma reflect (d : Input cal f β C₇ s H G)
    (y : (pre Y).2 = history P s e.right-history P s e.left) (k : Bool) :
    ScatteringLaw.jump P.N k (pre Y).2 = -Wside e s k := by
  let U : R3 ≃ₗᵢ[ℝ] R3 := LinearIsometryEquiv.neg ℝ
  have a : (pre Y).2 = Isometries.pair U U (ScatteredPair.initial e s) := by
    rw [y]
    apply Prod.ext <;> simp [U,Isometries.act,ScatteredPair.initial,history,GroupSystem.vRel]
  rw [a,ScatteringLaw.equivariant P.hN]
  exact congrArg Neg.neg (show ScatteringLaw.jump P.N k (ScatteredPair.initial e s) =
    Wside e s k from ite_eq_right (ScatteredPair.scale d).pin)

theorem exact_record (d : Input cal₀ f β C₇ (max Y.1 0) H G)
    (time : Y.1 ≤ T)
    (y : (pre Y).2 = history P (max Y.1 0) e.right-history P (max Y.1 0) e.left)
    (k : Bool) :
    ScatteringPin.event F P.N k (history P (max Y.1 0) e.left,Y) = ticket F e Y.1 k := by
  let s := max Y.1 0
  have h : KeplerVolume.clock T Y.1 = s := min_eq_right (max_le time (Initial.ends F))
  unfold ScatteringPin.event
  dsimp only
  rw [reflect d y]
  have l := JumpReading.equal (F:=F) e s (W:=Wside e s k)
  rw [← show (pre Y).2 = history P s e.right-history P s e.left from y] at l
  apply Prod.ext
  · simp only [KeplerVolume.output,h,ticket]
    exact l
  rfl

end
end CoulombR12.LaunchReading
