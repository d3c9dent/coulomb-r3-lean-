import CoulombR12.JumpPin.Uniform
import CoulombR12.CrudeMark.Capacity

/-! Uniform launch bound in two consecutive neighborhoods of the occupied set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (out start pre free scale rate)
open Passages Passages.Angles
variable {a T N Q p R C M u r s η c A : ℝ}
    {w : Coordinates.Range} {B : VlasovBackground} {cal : Calibration B}
    {n : ℕ} {x : RoughPin}

open Returns (Threshold returnCondition Weights Buffered)
open MarkPins (enlarged)
open Marks (wide)
variable {W : Weights} {F : FlowData a T} {S : Threshold W (Initial.law F.extended)}
    {G : Graph.Settings} {q τ ξ ρ δ h : ℝ} {J : Set PhasePoint}

def nearby (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) (n : ℕ) :=
  enlarged (Initial.inner F S n) ((n:ℝ)^(-(1/5:ℝ)))

def Capacity (F : FlowData a T) (J : Set PhasePoint) (A C M τ : ℝ) (n : ℕ) :=
  ∀ (q P : ℝ), 0 < q → (n:ℝ)^(-(1:ℝ)) ≤ P → P ≤ 2*(n:ℝ)^(-(1/4:ℝ)) →
    volume {y | JumpPin.Launch F J P q C M A y} ≤ ENNReal.ofReal ((n:ℝ)^τ * q * P ^ 2)

theorem capacity (F : FlowData a T)
    (S : Threshold W (Initial.law F.extended)) (h : returnCondition W F.toDensity)
    (ap : 0 ≤ A) (cl : 1 ≤ C) (mp : 0 ≤ M) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, Capacity F (nearby F S n) A C M τ n := by
  obtain ⟨c,cp,buf⟩ := Returns.layer_buffer S (Initial.initial_compact F) 3
  let D := CoulombR12.Comparison.bound F c
  let m := DatedPin.factor F C M
  have ml : 1 ≤ m := DatedPin.factor_lo F (zero_lt_one.trans_le cl) mp
  filter_upwards [JumpPin.volume_bound h S D cl ap mp tp one_pos cp,
    Flight.room F S cp (show (0:ℝ) < 1/4 by norm_num) (m*2),
    Flight.room F S cp (show (0:ℝ) < 1/5 by norm_num) 1]
    with n single room bound q P qp pl pu
  let K := CoulombR12.Comparison.region F S c n 2
  have ck : IsCompact K := S.compact_layer (Initial.initial_compact F) n c 2
  have bk : K ⊆ closedBall (0:PhasePoint) D := fun x e => mem_closedBall_zero_iff.mpr
    ((CoulombR12.Comparison.range F S cp n 2 (by decide)).bound x e)
  have bf : Buffered S c n K := buf n 2 (by decide)
  have fit : enlarged (nearby F S n) (m * P) ⊆ K := by
    rintro z ⟨x,⟨y,i,l⟩,d⟩
    rw [one_mul] at bound
    apply S.next_layer (j:=1) (S.next_layer (j:=0) (by rw [S.start_layer]; exact i) (l.trans bound))
    rw [mul_assoc] at room
    exact d.trans ((mul_le_mul_of_nonneg_left pu (zero_le_one.trans ml)).trans room)
  exact single K ck bk bf _ _ q fit pl qp _ (fun _ i => i)

lemma widths (nn : 1 ≤ N) (qp : 0 < q) (qu : q ≤ 1) (lo : N^(-(1/3:ℝ)) ≤ 2*q)
    (rp : 0 ≤ ρ) (ru : ρ ≤ 1/12) :
    N^(-(1:ℝ)) ≤ wide N ρ q ∧ wide N ρ q ≤ 2 * N^(-(1/4:ℝ)) := by
  constructor
  · apply le_trans _ (Marks.split (zero_lt_one.trans_le nn) qp qu)
    apply Real.rpow_le_rpow_of_exponent_le nn
    linarith
  have np := zero_lt_one.trans_le nn
  apply le_of_sq_le_sq _ (by positivity)
  rw [Initial.wide_sq np qp,mul_pow,←Real.rpow_mul_natCast np.le,div_le_iff₀ qp]
  calc
    _ ≤ N^(-(1/4:ℝ)*(↑(2:ℕ):ℝ) + -(1/3:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le nn
      push_cast
      linarith
    _ ≤ _ := by
      rw [Real.rpow_add np]
      apply (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ N^(-(1/4:ℝ)*(↑(2:ℕ):ℝ)))).trans
      rw [mul_assoc ((2:ℝ)^2),mul_left_comm ((2:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith : 2*q ≤ 2^2*q) (by positivity)


end
end CoulombR12.PinDensity
