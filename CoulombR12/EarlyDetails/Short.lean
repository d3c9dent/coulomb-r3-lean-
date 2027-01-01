import CoulombR12.EarlyDetails.Dates
import CoulombR12.EarlyDetails.Threshold

/-! Total switched cost in the low effective-number branch at an actual first self threshold, including negative dates and both logarithmic factors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EarlyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Scattering (halfCore)
open MarkDetails (logFee)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R J ψ Ω ν : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

open Returns (Threshold Weights)
open ScatterPrice (switched Data)
open LargeDeflection (earlyRate early_nn)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {r : ℝ} {Y : Set KeplerVolume.Sample}

def first (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (n : ℕ) (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M q h r D : ℝ) (y : KeplerVolume.Sample) : Prop :=
  ∃ (P : GroupSystem n) (e : LocalEdge P) (f : Profile P e.left e.right),
    Data F S cal w A M q h r D f y ∧ Dates.Ready cal A w.p Λ d M P ∧
      Marks.marked F.base A.ψ e ∧ P.N^(100*A.ψ) ≤ e.initialScale * Marks.weight e T A.Tbar A.A

theorem short (nn : 3 ≤ (n:ℝ)) (size : TreeVolume.infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 1 ≤ h) (mp : 0 ≤ M) (base : 1 ≤ effective n q)
    (cut : effective n q ≤ (n:ℝ)^(9*(100*A.ψ)/8))
    (all : ∀ y ∈ Y, first F S n cal w A Λ d M q h r D y ∧ y.2.1 < halfCore n q) :
    switched F.base w A n q h Y ≤ ENNReal.ofReal
      (earlyRate cal w A M * ((1+M)/(F.base.T+A.Tbar)) * Real.log n *
        (2*upperFee cal A n * (n:ℝ)^(-1-5*(100*A.ψ)/32:ℝ))) := by
  rcases Y.eq_empty_or_nonempty with emp|⟨y,hy⟩
  · simp [emp,switched]
  obtain ⟨P,e,f,u,z,tag,hit⟩ := (all y hy).1
  have l := (self z tag hit).2.2
  rw [←JumpTest.height u.toMatch,z.size] at l
  have np : 0 < (n:ℝ) := by linarith
  have p := pos_of_mul_pos_left ((Real.rpow_pos_of_pos np _).trans_le l) f.Dscale_pos.le
  have v : (n:ℝ)^(100*A.ψ) ≤ 2*upperFee cal A n*h :=
    (l.trans (mul_le_mul_of_nonneg_left u.heights.2 p.le)).trans_eq (by ring)
  have a₁ := small np qp (zero_lt_one.trans_le hp) (by positivity) v cut
  have ln := Real.log_nonneg (by linarith : 1 ≤ (n:ℝ))
  refine (strip (S:=S) (r:=r) (D:=D) nn size qp hp mp base (fun x hx => ?_)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (a₁.1.trans a₁.2)
      (by positivity [early_nn cal w A M,F.base.hT,A.tp])))
  obtain ⟨⟨P',e',f',u',_⟩,v'⟩ := all x hx
  exact ⟨⟨P',e',f',u'⟩,v'⟩

end
end CoulombR12.EarlyDetails
