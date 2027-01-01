import CoulombR12.CrudeMark.Separate

/-! Return-volume bound for the reduced tolerance, uniform in both pin scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CrudeMark
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
open TreeVolume (project pack)
open Marks (wide)
open ForceGap (price)
open PairTree (amount)
open CoulombR3.Section2.Background
variable {N q q₀ B₁ ξ : ℝ}
    (z : Entry obs ε η k a₀) (atM : AtMark z j)
    (out : ¬paired a₀.q j)
    (info : ChordSection.Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (bills : ForceGap.Uniform F w A τ n)
    {t₁ : Pins.Times n}
    (ht : t₁ ∈ Seeds.useTimes w F.base A d M Z k b obs.hn (obs.hc z.x) H a₀.free)
    (sh : Volume.OnShell L a₀.F obs.hn (obs.hc z.x))
    (rel : Seeds.reads (Specification.Seat.zero a₀) (obs.paths z.x)
      (project a₀.q t₁) (boxScaleP0 n v) y₁)

open Returns (Buffered)
open MarkPins (enlarged)
variable (tp : 0 < τ) (tiny : price A τ ≤ 1/12)

include tp in
lemma lower (nn : 1 ≤ N) (qp : 0 < q) (qu : q ≤ 1) :
    N^(-(1:ℝ)) ≤ wide N (price A τ) q := by
  apply le_trans _ (Marks.split (zero_lt_one.trans_le nn) qp qu)
  apply Real.rpow_le_rpow_of_exponent_le nn
  unfold ForceGap.price
  linarith only [A.pp,tp]

include tiny in
lemma upper (nn : 1 ≤ N) (qp : 0 < q) (lo : N^(-(1/3:ℝ)) ≤ 2*q) :
    wide N (price A τ) q ≤ 2 * N^(-(1/4:ℝ)) := by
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

def Capacity (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M τ : ℝ) (n : ℕ) (J : Set PhasePoint) :=
  ∀ q : ℝ, 0 < q → q ≤ 1 → (n:ℝ)^(-(1/3:ℝ)) ≤ 2*q →
    ∀ {Y H L : ℝ} {ν : Measure RoughPin} [SFinite ν], TreeVolume.Control A.Tbar σ Y H L ν →
    0 < Y → ∀ E : Set (PhasePoint × RoughPin), (∀ x ∈ E, DatedPin.Separate F J
      (wide n (price A τ) q) q (Measured.size w cal) M A.Tbar x.1 x.2) →
      (volume.prod ν) E ≤ ENNReal.ofReal L *
        ENNReal.ofReal ((n:ℝ)^τ * wide n (price A τ) q ^ 2)

include tiny tp in
theorem capacity (w : Coordinates.Range) (cal : Calibration F.base)
    (S : Threshold W (Initial.law F.extended)) (h : returnCondition W F.toDensity)
    (mp : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ J₁ : Set PhasePoint, J₁ ⊆ Initial.inner F S n →
      Capacity F w cal A M τ n J₁ := by
  obtain ⟨c,cp,buf⟩ := Returns.layer_buffer S (Initial.initial_compact F) 2
  let D := CoulombR12.Comparison.bound F c
  let m := DatedPin.factor F (Measured.size w cal) M
  have cl := Measured.size_lo w cal
  have ml : 1 ≤ m := DatedPin.factor_lo F (zero_lt_one.trans_le cl) mp
  filter_upwards [DatedPin.separate_volume h S D cl A.tp.le mp tp one_pos cp,
    Flight.room F S cp (show (0:ℝ) < 1/4 by norm_num) (m*2),eventually_ge_atTop (1:ℕ)]
    with n single room hn J₁ sub q qp qu lo Y H L ν iν ctrl yp E e
  let K := CoulombR12.Comparison.region F S c n 1
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ck : IsCompact K := S.compact_layer (Initial.initial_compact F) n c 1
  have bk : K ⊆ closedBall (0:PhasePoint) D := fun x e => mem_closedBall_zero_iff.mpr
    ((CoulombR12.Comparison.range F S cp n 1 (by decide)).bound x e)
  have bf : Buffered S c n K := buf n 1 (by decide)
  have fit : enlarged J₁ (m * wide n (price A τ) q) ⊆ K := by
    rintro z ⟨x,i,d⟩
    apply S.next_layer (j:=0) (by rw [S.start_layer]; exact sub i)
    rw [mul_assoc] at room
    exact d.trans ((mul_le_mul_of_nonneg_left (upper tiny nn qp lo)
      (zero_le_one.trans ml)).trans room)
  exact single K ck bk bf J₁ _ q fit (lower tp nn qp qu) qp ctrl yp E e

end
end CoulombR12.CrudeMark
