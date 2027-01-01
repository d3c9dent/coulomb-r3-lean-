import CoulombR12.LaunchReading.Independent

/-! A full comparison interval on the observed side follows from the date alone, even if there was no distant physical visit. -/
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

theorem quarter (u : ScatteredPair.Large cal β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal f β C₇ ξ s r D) :
    radius P.N f.Q / f.Q ≤ f.lag/4 := by
  have x := u.funds
  have np := P.hN
  have nn : 1 ≤ P.N := by linarith [x.size]
  have z := JumpScale.ratio d.toMatch nn d.level (by linarith : 5*(ξ/5) ≤ ξ) x.theta
  have rp := Marks.radius_pos np f.hQ
  have a : radius P.N f.Q * P.N^(ξ/5) ≤ f.Q :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nn
      (by linarith : ξ/5 ≤ 2*(ξ/5))) rp.le).trans z
  have w : radius P.N f.Q / f.Q * P.N^(ξ/5) ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one f.hQ];exact a
  have lag := x.lag
  rw [←d.cell,div_le_iff₀ f.law.lp] at lag
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np (ξ/5))
  linarith only [lag,w]

theorem endcap (g : Center f C₇ s H) (ht : t ∈ Icc 0 P.t₁) (far : H ≤ |t-s|) :
    let b := s+Scattering.direction (ScatteredPair.side s t) H
    Arc f s b b H (slope f.c C₇) := by
  intro b
  have sh := g.short
  have m : b ∈ uIcc s t ∧ |b-s| = H := by
    rcases le_or_gt s t with a|a
    · rw [abs_of_nonneg (sub_nonneg.mpr a)] at far
      simp only [b,Scattering.direction,ScatteredPair.side,decide_eq_true a,↓reduceIte,
        uIcc_of_le a,add_sub_cancel_left,abs_of_pos sh,and_true]
      exact ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos (sub_nonpos.mpr a.le)] at far
    simp only [b,Scattering.direction,ScatteredPair.side,decide_eq_false a.not_ge,
      Bool.false_eq_true,↓reduceIte,uIcc_of_ge a.le,add_sub_cancel_left,abs_neg,
      abs_of_pos sh,and_true]
    exact ⟨by linarith,by linarith⟩
  exact ⟨g.date,uIcc_subset_Icc g.date ht m.1,right_mem_uIcc,m.2.le,Or.inl rfl⟩

end
end CoulombR12.ComparisonVisit
