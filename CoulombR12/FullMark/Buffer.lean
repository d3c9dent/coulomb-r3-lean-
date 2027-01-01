import CoulombR12.FullMark.Scales
import CoulombR12.FullMark.Separate

/-! The joint estimates hold simultaneously for all dyadic shells on the initial core. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FullMark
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
open Measured (Frame Data Ready tolerance multiplier flight anchor)
open MarkPins (enlarged)
open Returns (Weights Threshold Buffered returnCondition)
open FirstEquality (power power_plus power_le)

open Measured (loss Tight)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)} {c₀ : ℝ}

variable {w₁ : Weights}

structure Bounds (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v η : ℝ) (n : ℕ) (J₁ : Set PhasePoint) : Prop where
  pair : ∀ Q u : ℝ, Budget w A n v Q → (n:ℝ)^(-(1/3:ℝ)) ≤ 2*Q → u ∈ Icc 0 σ →
    ∀ E : Set Returns.Chart.Twin, (∀ x ∈ E, DatedPin.Block F J₁
      (tol w F cal A M C₀ n v Q) Q (Measured.size w cal) u x.1 x.2) →
      volume E ≤ ENNReal.ofReal ((n:ℝ)^η * Q^2 * tol w F cal A M C₀ n v Q ^ 4)
  alone : ∀ Q : ℝ, Budget w A n v Q → (n:ℝ)^(-(1/3:ℝ)) ≤ 2*Q →
    ∀ {Y H L : ℝ} {ν : Measure RoughPin} [SFinite ν], TreeVolume.Control A.Tbar σ Y H L ν →
    0 < Y → ∀ E : Set (PhasePoint × RoughPin), (∀ x ∈ E, DatedPin.Separate F J₁
      (tol w F cal A M C₀ n v Q) Q (Measured.size w cal) M A.Tbar x.1 x.2) →
      (volume.prod ν) E ≤ ENNReal.ofReal L *
        ENNReal.ofReal ((n:ℝ)^η * tol w F cal A M C₀ n v Q ^ 2)

theorem bounds (w : Coordinates.Range) (cal : Calibration F.base) (C₀ : ℝ)
    (S₀ : Threshold W₀ (Initial.law F.extended)) (h : returnCondition W₀ F.toDensity)
    (small : Tight F.base A v) (mp : 0 ≤ M) (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ J₁ : Set PhasePoint, J₁ ⊆ Initial.inner F S₀ n →
      Bounds F w cal A M C₀ v η n J₁ := by
  obtain ⟨c,cp,buf⟩ := Returns.layer_buffer S₀ (Initial.initial_compact F) 2
  let D := CoulombR12.Comparison.bound F c
  let m := DatedPin.factor F (Measured.size w cal) M
  have dp : 0 < D := by unfold D CoulombR12.Comparison.bound; linarith [F.hc₀]
  have cl := Measured.size_lo w cal
  have ml : 1 ≤ m := DatedPin.factor_lo F (zero_lt_one.trans_le cl) mp
  filter_upwards [DatedPin.paired_volume h S₀ dp cl he one_pos cp,
    DatedPin.separate_volume h S₀ D cl A.tp.le mp he one_pos cp,
    Flight.room F S₀ cp (show (0:ℝ) < 1/4 by norm_num) (m*(amplifier w F cal M C₀*2))]
    with n pair single room J₁ sub
  let K := CoulombR12.Comparison.region F S₀ c n 1
  have ck : IsCompact K := S₀.compact_layer (Initial.initial_compact F) n c 1
  have bk : K ⊆ closedBall (0:PhasePoint) D := fun x e => mem_closedBall_zero_iff.mpr
    ((CoulombR12.Comparison.range F S₀ cp n 1 (by decide)).bound x e)
  have bf : Buffered S₀ c n K := buf n 1 (by decide)
  have fit (Q : ℝ) (sc : Budget w A n v Q) (q : (n:ℝ)^(-(1/3:ℝ)) ≤ 2*Q) :
      enlarged J₁ (m * tol w F cal A M C₀ n v Q) ⊆ K := by
    rintro z ⟨x,i,d⟩
    apply S₀.next_layer (j:=0) (by rw [S₀.start_layer]; exact sub i)
    rw [mul_assoc] at room
    exact d.trans ((mul_le_mul_of_nonneg_left (upper cal M C₀ sc small q)
      (zero_le_one.trans ml)).trans room)
  constructor
  · intro Q u sc q hu E e
    have b := le_mul_of_one_le_left (pos sc cal M C₀).le ml
    exact pair K ck bk bf J₁ _ Q u
      (fun _ ⟨x,i,d⟩ => fit Q sc q ⟨x,i,d.trans b⟩) (lower cal M C₀ sc) sc.pos sc.top hu E e
  intro Q sc q Y H L ν iν ctrl yp E e
  exact single K ck bk bf J₁ _ Q (fit Q sc q) (lower cal M C₀ sc) sc.pos ctrl yp E e

end
end CoulombR12.FullMark
