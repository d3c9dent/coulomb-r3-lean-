import CoulombR12.LargeDeflection.Exponents

/-! Fixed thresholds for the fast, large-deflection case and their uniform consequences for dyadic bins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LargeDeflection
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
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}
open ElasticEnergy (bound seed inside Buffer)
open Returns (Seed)
open ScatterPrice (Data center center_one small c₂)
variable {α τ d ψ ω γ : ℝ} {Λ : Finset ℝ}
variable {v₀ Z J U : ℝ}
open ScatterPrice (switched coefficient)
open PlainJump (Frame)
open Passages.Marks (low weight noMark marked)

theorem beat (S : Threshold W₀ (Initial.law F.extended)) (cp : 0 < c) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-δ) ≤ c*(S.s n)^4 := by
  filter_upwards [S.beats (by norm_num : (0:ℝ) ≤ 4) dp c⁻¹] with n h
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast] at h
  exact (inv_mul_le_iff₀ cp).mp h

structure Dominant (N δ Q H : ℝ) : Prop where
  fast : N^(-δ) ≤ Q
  speed : Q ≤ 1
  big : N^(-δ)*effective N Q ≤ H
  cap : H ≤ N^δ*effective N Q

lemma dominant (np : 0 < N) (cp : 0 < c) (sp : 0 < s) (sl : s ≤ 1)
    (u : N^(-δ) ≤ c*s^4) (v : c*s^2 < Q) (ql : Q ≤ 1)
    (hi : c*s^4*effective N Q < H) (cap : H ≤ N^δ*effective N Q) :
    Dominant N δ Q H := by
  have qp : 0 < Q := (by positivity : 0 < c*s^2).trans v
  exact ⟨u.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one sp.le sl (by norm_num : 2 ≤ 4)) cp.le).trans v.le),ql,
    (mul_le_mul_of_nonneg_right u (by unfold effective;positivity)).trans hi.le,cap⟩

variable (z₀ : Dominant N δ Q H)
include z₀

lemma Dominant.height (np : 0 < N) : N^(1-4*δ) ≤ H := by
  have qp := (Real.rpow_pos_of_pos np _).trans_le z₀.fast
  calc
    _ = N^(-δ)*(N*(N^(-δ))^3) := by
      rw [←Real.rpow_mul_natCast np.le,show 1-4*δ = -δ+(1+ -δ*(↑(3:ℕ):ℝ)) by push_cast;ring,
        Real.rpow_add np,Real.rpow_add np,Real.rpow_one]
    _ ≤ N^(-δ)*effective N Q := by unfold effective;gcongr;exact z₀.fast
    _ ≤ _ := z₀.big

lemma Dominant.upper (np : 0 < N) : H ≤ N^(1+δ) := by
  refine z₀.cap.trans ?_
  rw [Real.rpow_add np,Real.rpow_one,mul_comm N]
  have k : Q^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ ((Real.rpow_pos_of_pos np _).le.trans z₀.fast) z₀.speed 3
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right np.le k) (by positivity)

lemma Dominant.bins (np : 0 < N) (two : 2 ≤ N^δ) (qs : Q ≤ 2*q) (hs : H ≤ 2*h) :
    N^(-2*δ) ≤ q ∧ N^(1-5*δ) ≤ h := by
  have z (x y : ℝ) (l : N^x ≤ 2*y) : N^(x-δ) ≤ y := by
    have yp := (Real.rpow_pos_of_pos np _).trans_le l
    rw [Real.rpow_sub np,div_le_iff₀ (by positivity),mul_comm y]
    exact l.trans (mul_le_mul_of_nonneg_right two (by linarith))
  rw [show -2*δ = -δ-δ by ring,show 1-5*δ = 1-4*δ-δ by ring]
  exact ⟨z _ _ (z₀.fast.trans qs),z _ _ ((z₀.height np).trans hs)⟩

end
end CoulombR12.LargeDeflection
