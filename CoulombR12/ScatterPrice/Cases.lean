import CoulombR12.ScatterPrice.Volume

/-! A single volume estimate including the large tolerance and large off-pair cases. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatterPrice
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

lemma alt (ep : 0 ≤ η) (nn : 1 ≤ (n:ℝ))
    (qp : 0 < q) (hp : 0 < h) (wide : small cal₀ M*q ≤ r+D)
    (all : ∀ y ∈ Y, Carries F S n cal₀ w A₁ M q h r D y) :
    volume Y ≤ ENNReal.ofReal (limit F cal₀ w.β A₁.Tbar M*(n:ℝ)^η*(scaleP n q h)^3*q*(r+D)^2) := by
  have np := zero_lt_one.trans_le nn
  have k := full_nn cal₀ w.β M A₁.tp.le
  have l := small_pos cal₀ M
  have j := limit_nn F cal₀ w.β A₁.Tbar M
  have x := PinDensity.scale_pos np qp hp
  have b : full cal₀ w.β A₁.Tbar M ≤ limit F cal₀ w.β A₁.Tbar M * (small cal₀ M)^2 :=
    (div_le_iff₀ (pow_pos l 2)).mp (le_max_right ..)
  have a := bulk (Y:=Y) (F:=F) (S:=S) (cal₀:=cal₀) (w:=w) (A₁:=A₁)
    (M:=M) (D:=D) (r:=r) (s:=-A₁.Tbar) (t:=T) np qp hp zero_le_one
    (by rw [mul_one,sub_neg_eq_add];exact le_rfl)
    (fun y hy => ⟨all y hy,by obtain ⟨P,e,f,d⟩ := all y hy;exact d.time⟩)
  apply a.trans (ENNReal.ofReal_le_ofReal _)
  have u := Real.one_le_rpow nn ep
  calc
    _ ≤ limit F cal₀ w.β A₁.Tbar M * small cal₀ M^2 *(scaleP n q h)^3*q^3*1 := by gcongr
    _ = limit F cal₀ w.β A₁.Tbar M * 1 *(scaleP n q h)^3*q*(small cal₀ M*q)^2 := by ring
    _ ≤ _ := by gcongr

theorem volume_price (ep : 0 ≤ η) (nn : 1 ≤ (n:ℝ)) (cp : 0 < c)
    (qp : 0 < q) (hp : 0 < h) (mp : 0 ≤ M) (dp : 0 ≤ D) (xp : 0 < ξ)
    (large : ScatteredPair.Large cal₀ w.β (center cal₀ M) ξ n)
    (level : (n:ℝ)^ξ ≤ h) (money : Budget F S n cal₀ w A₁ M c η)
    (all : ∀ y ∈ Y, Observed F S n cal₀ w A₁ M c q h r D y) :
    volume Y ≤ ENNReal.ofReal (limit F cal₀ w.β A₁.Tbar M*(n:ℝ)^η*(scaleP n q h)^3*q*(r+D)^2) := by
  rcases le_total (r+D) (small cal₀ M*q) with narrow|wide
  · apply (scatter nn cp qp hp mp dp xp large level narrow money all).trans
    have np := zero_lt_one.trans_le nn
    have p := PinDensity.scale_pos np qp hp
    apply ENNReal.ofReal_le_ofReal
    unfold limit
    gcongr
    exact le_max_left ..
  exact alt ep nn qp hp wide (fun _ i => (all _ i).carries)

end
end CoulombR12.ScatterPrice
