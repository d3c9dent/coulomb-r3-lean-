import CoulombR12.EarlyDetails.Mass
import CoulombR12.LargeDeflection.Ready

/-! Every negative pin in a self-height bin belongs to a strip of length M times the half core. Integrate the whole strip including these times. -/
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
open ScatterPrice (Carries switched Data)
open LargeDeflection (earlyRate early_nn)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {r : ℝ} {Y : Set KeplerVolume.Sample} {y : KeplerVolume.Sample}

theorem width (hi : 1 ≤ f.Dscale) (qp : 0 < q) (l : q ≤ f.Q)
    (base : 1 ≤ effective P.N q) : f.h ≤ halfCore P.N q := by
  have a : effective P.N q ≤ effective P.N f.Q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ qp.le l 3) P.hN.le
  have g : effective P.N q ≤ effective P.N f.Q*f.Dscale :=
    a.trans (le_mul_of_one_le_right (zero_le_one.trans (base.trans a)) hi)
  have mp := zero_lt_one.trans_le base
  rw [f.relations.2.1]
  refine (inv_anti₀ (Real.sqrt_pos.mpr mp) (Real.sqrt_le_sqrt g)).trans ?_
  rw [Real.sqrt_eq_rpow,←Real.rpow_neg mp.le]
  exact Real.rpow_le_rpow_of_exponent_le base (by norm_num)

theorem dates (qp : 0 < q) (hp : 1 ≤ h) (mp : 0 ≤ M)
    (base : 1 ≤ effective n q) (z : Data F S cal w A M q h r D f y) :
    -(M*halfCore n q) ≤ y.2.1 := by
  have b : |y.2.1-f.tau| ≤ M*duration e := z.dates.1
  rw [←width_eq f z.speed] at b
  have a := width (hp.trans z.heights.1) qp z.speeds.1 (by rw [z.number];exact base)
  rw [z.number] at a
  have l := (abs_le.mp (b.trans (mul_le_mul_of_nonneg_left a mp))).1
  linarith only [l,f.htau.1]

theorem strip (nn : 3 ≤ (n:ℝ)) (size : TreeVolume.infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 1 ≤ h) (mp : 0 ≤ M) (base : 1 ≤ effective n q)
    (all : ∀ y ∈ Y, Carries F S n cal w A M q h r D y ∧ y.2.1 < halfCore n q) :
    switched F.base w A n q h Y ≤ ENNReal.ofReal
      (earlyRate cal w A M * ((1+M)/(F.base.T+A.Tbar)) * Real.log n *
        (q^3/h * halfCore n q)) := by
  have tp := add_pos F.base.hT A.tp
  have g : 0 < halfCore n q := Real.rpow_pos_of_pos (zero_lt_one.trans_le base) _
  have a : ∀ y ∈ Y, Carries F S n cal w A M q h r D y ∧
      y.2.1 ∈ Icc (-(M*halfCore n q)) (halfCore n q) := by
    intro y hy
    refine ⟨(all y hy).1,?_,(all y hy).2.le⟩
    obtain ⟨P,e,f,z⟩ := (all y hy).1
    exact dates qp hp mp base z
  have u := ScatterPrice.strip nn size qp (zero_lt_one.trans_le hp)
    (by positivity : 0 ≤ (1+M)*halfCore n q/(F.base.T+A.Tbar))
    (by rw [mul_div_cancel₀ _ tp.ne'];exact le_of_eq (by ring)) a
  exact u.trans_eq (by unfold earlyRate;congr 1;ring)

end
end CoulombR12.EarlyDetails
