import CoulombR12.Measured.Fast

/-! Separate marks. Bound the time window and the inverse-velocity cost at the common exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

open Initial (ud)
open MarkPins (disk sharpPrice)
def gain (N : ℝ) := N^(-(2*ud))

def area (R : ℝ) := 257 * unitBallVolumeR3 * R^2
def direct (F : FlowData a σ) (A : Graph.Settings) (R M : ℝ) :=
  ((σ+A.Tbar)+M) * area R + 16*growth F.toDensity

lemma area_nn (R : ℝ) : 0 ≤ area R := by unfold area; positivity [unitBallVolumeR3_nonneg]
lemma direct_nn (F : FlowData a σ) (A : Graph.Settings) (R : ℝ) (mp : 0 ≤ M) :
    0 ≤ direct F A R M := by
  unfold direct
  positivity [Initial.ends F,A.tp,area_nn R,growth_pos F.toDensity]

lemma velocity_price (F : FlowData a σ) (n₁ : 1 ≤ (n:ℝ)) (big : (n:ℝ)^(-ud) ≤ q₁) :
    (cutoffV F q₁)⁻¹ * LaunchTest.tolerance n ≤ 16*growth F.toDensity * gain n := by
  have np := zero_lt_one.trans_le n₁
  have qp := (Real.rpow_pos_of_pos np _).trans_le big
  have h : LaunchTest.tolerance n ≤ gain n * q₁ := by
    unfold gain
    refine le_trans ?_ (mul_le_mul_of_nonneg_left big (by positivity))
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n₁
      (show -Initial.regularity ≤ _ by linarith [Initial.spare,Initial.ud_pos])
  have g := growth_pos F.toDensity
  rw [mul_comm (gain _) q₁] at h
  rw [cutoffV,inv_div]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16*growth F.toDensity/q₁)).trans_eq
    (by field_simp)

lemma delay (n₁ : 1 ≤ N) (qp : 0 < q₁) (top : q₁ ≤ 1) :
    radius N q₁ * q₁ ≤ gain N := by
  have np := zero_lt_one.trans_le n₁
  have rp := Real.sqrt_pos.mpr qp
  have eq : radius N q₁ * q₁ = (Real.sqrt N)⁻¹ * Real.sqrt q₁ := by
    rw [Passages.radius,div_mul_eq_mul_div,div_eq_iff rp.ne',mul_assoc,←pow_two,Real.sq_sqrt qp.le]
  rw [eq]
  refine (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr top)).trans ?_
  rw [Real.sqrt_eq_rpow,←Real.rpow_neg np.le]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by unfold ud; norm_num)

lemma window_price (n₁ : 1 ≤ N) (qp : 0 < q₁) (top : q₁ ≤ 1) (mp : 0 ≤ M) :
    window M N q₁ * area (R*q₁) ≤ M*area R * gain N := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (delay n₁ qp top)
    (mul_nonneg mp (area_nn R)))
  apply le_of_eq
  unfold window area
  field_simp

lemma ball_price (np : 0 < N) (qp : 0 < q₁) (small : q₁ ≤ N^(-ud)) :
    area (R*q₁) ≤ area R * gain N := by
  have h := pow_le_pow_left₀ qp.le small 2
  rw [← Real.rpow_mul_natCast np.le, show -ud*↑(2:ℕ) = -(2*ud) by push_cast; ring] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (area_nn R))
  unfold area
  exact le_of_eq (by ring)

end
end CoulombR12.Measured
