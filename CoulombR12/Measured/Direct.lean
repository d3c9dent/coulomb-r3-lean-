import CoulombR12.Measured.Delay

/-! A common polynomial saving for the conditional measure of each separate mark. -/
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

lemma cheap (F : FlowData a σ) (A : Graph.Settings) (R : ℝ) (np : 0 < N)
    (qp : 0 < q₁) (small : q₁ ≤ N^(-ud)) (mp : 0 ≤ M) :
    disk (σ- -A.Tbar) (R*q₁) ≤ ENNReal.ofReal (direct F A R M * gain N) := by
  have h : 0 ≤ σ + A.Tbar := add_nonneg (Initial.ends F) A.tp.le
  rw [disk,sub_neg_eq_add,←ENNReal.ofReal_mul h]
  apply ENNReal.ofReal_le_ofReal
  have g := mul_le_mul_of_nonneg_left (ball_price (R:=R) np qp small) h
  apply g.trans
  rw [direct,add_mul _ (16*growth F.toDensity),←mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right mp) (area_nn R))
    (Real.rpow_nonneg np.le _)).trans (le_add_of_nonneg_right
      (by unfold gain; positivity [growth_pos F.toDensity] : 0 ≤ 16*growth F.toDensity*gain N))

lemma exact_charge (F : FlowData a σ) (A : Graph.Settings) (R D : ℝ) (n₁ : 1 ≤ (n:ℝ))
    (qp : 0 < q₁) (top : q₁ ≤ 1) (big : (n:ℝ)^(-ud) ≤ q₁) (mp : 0 ≤ M) :
    sharpPrice D (R*q₁) (window M n q₁) (cutoffV F q₁) n ≤
      ENNReal.ofReal D * ENNReal.ofReal (direct F A R M * gain n) := by
  have np := zero_lt_one.trans_le n₁
  have w : 0 ≤ window M n q₁ := by unfold window; positivity [Marks.radius_pos np qp]
  have h := MarkPins.cutoffV_pos F qp
  apply mul_le_mul_right
  rw [disk,←ENNReal.ofReal_mul w,←ENNReal.ofReal_mul (inv_pos.mpr h).le,
    ← ENNReal.ofReal_add (by positivity [unitBallVolumeR3_nonneg])
      (by unfold LaunchTest.tolerance; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [direct,add_mul]
  refine add_le_add ((window_price (R:=R) n₁ qp top mp).trans ?_)
    (velocity_price F n₁ big)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg (Initial.ends F) A.tp.le)) (area_nn R))
    (Real.rpow_nonneg np.le _)

def splitLaw (F : FlowData a σ) (A : Graph.Settings) (J₁ : Set PhasePoint)
    (n : ℕ) (P₁ R M Q : ℝ) (z : PhasePoint) : Set RoughPin :=
  if Q ≤ (n:ℝ)^(-ud) then {y | y.1 ∈ Icc (-A.Tbar) σ ∧ ‖y.2.2‖ ≤ R*Q}
  else separate F J₁ P₁ (R*Q) M n Q z

theorem split_bound {μ : Measure RoughPin}
    (d₀ : TreeVolume.Control A.Tbar σ C K Y μ)
    (cp : 0 < C) (h : ∃ H H' L D, J₁ ⊆ H ∧ Initial.Parent F H H' L D 1 n z₁)
    (n₁ : 1 ≤ (n:ℝ)) (qp : 0 < q₁) (top : q₁ ≤ 1) (mp : 0 ≤ M)
    (rp : 0 < R) (pp : 0 < P₁)
    (fast : (n:ℝ)^(-ud) < q₁ → Fast F A n q₁ P₁) :
    μ (splitLaw F A J₁ n P₁ R M q₁ z₁) ≤
      ENNReal.ofReal Y * ENNReal.ofReal (direct F A R M * gain n) := by
  unfold splitLaw
  split
  next m =>
    exact (MarkPins.rect (s:=-A.Tbar) (t:=σ) d₀ cp (mul_pos rp qp) (fun _ i => i)).trans
      (mul_le_mul_right (cheap F A R (zero_lt_one.trans_le n₁) qp m mp) _)
  next m =>
    obtain ⟨_,_,_,_,l,g⟩ := h
    have f := fast (lt_of_not_ge m)
    exact (MarkPins.sharp d₀ cp (mul_pos rp qp) (MarkPins.cutoffV_pos F qp)
      pp l g f.room _).trans (exact_charge F A R Y n₁ qp top (lt_of_not_ge m).le mp)

end
end CoulombR12.Measured
