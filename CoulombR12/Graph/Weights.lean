import CoulombR12.Graph.Boost
import CoulombR12.Graph.Uniform

/-! Prefix graph masses and graph time laws. Marked edges always use
the full reference interval, not the physical stopping interval. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}

structure Settings where
  A : ℝ
  Tbar : ℝ
  ψ : ℝ
  ε : ℝ
  ζ : ℝ
  κ : ℝ
  a : ℝ
  ap : 0 < A
  tp : 0 < Tbar
  pp : 0 < ψ
  ep : 0 < ε

def inflation (B : VlasovBackground) (ψ : ℝ) :=
  100*((count B.T (cell B.T B.L0) : ℝ)+1)*(100*ψ)
def budget (B : VlasovBackground) (ψ : ℝ) (e : LocalEdge P) :=
  P.N^(inflation B ψ)/e.initialScale
def gain (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :=
  factor P.N e.initialScale r.ζ (r.ε*e.initialScale) (signal B e t)
def realMass (B : VlasovBackground) (r : Settings) (e : LocalEdge P) :=
  wt e B.T r.Tbar r.A
def raised (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :=
  boost P.N (toll P.N e.initialScale r.κ r.a) (gain B r e t) (realMass B r e t)
def ratio (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :=
  raised B r e t / realMass B r e t
def total (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :=
  if marked B r.ψ e then budget B r.ψ e else raised B r e t
def law (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :=
  if marked B r.ψ e then uniform B.T (budget B r.ψ e)
  else ENNReal.ofReal (ratio B r e t) •
    (e.omega B.T r.Tbar r.A).restrict (Iic t)
def enlarged (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :=
  ¬ marked B r.ψ e ∧ realMass B r e t < total B r e t


variable {r₀ : Settings} {E : Set ℝ}

structure Setup (P : GroupSystem n) : Prop where
  h0 : P.t₀ = 0
  n₃ : 3 ≤ P.N

namespace Setup
variable (H : Setup P)
include H

theorem pos (e : LocalEdge P) : 0 < e.initialScale := (Marks.trace H.h0 e).speed

theorem omega (B : VlasovBackground) (r : Settings) (e : LocalEdge P) :
    Sync.Law (e.omega B.T r.Tbar r.A)
      (-P.pulseInitialWindow e.left e.right r.Tbar) P.t₁ :=
  Sync.omega_law e H.h0 B.hT r.tp r.ap H.n₃

theorem prefix_pos (B : VlasovBackground) (r : Settings) (e : LocalEdge P)
    (ht : t ∈ Icc 0 P.t₁) : 0 < realMass B r e t := by
  have a := H.omega B r e
  have x : 0 < P.r e.left e.right 0 := (Marks.trace H.h0 e).pos 0
    (left_mem_Icc.mpr (ht.1.trans ht.2))
  have y : -P.pulseInitialWindow e.left e.right r.Tbar < t :=
    (neg_neg_of_pos (lt_min r.tp (div_pos x (H.pos e)))).trans_le ht.1
  exact a.left ▸ a.strict (left_mem_Icc.mpr a.lt.le) ⟨y.le,ht.2⟩ y

theorem ratio_lb (B : VlasovBackground) (r : Settings) (e : LocalEdge P)
    (ht : t ∈ Icc 0 P.t₁) : 1 ≤ ratio B r e t :=
  (one_le_div (H.prefix_pos B r e ht)).mpr (retain ..)

theorem allot (B : VlasovBackground) (ψ : ℝ) (e : LocalEdge P) :
    0 < budget B ψ e := div_pos (Real.rpow_pos_of_pos P.hN _) (H.pos e)

theorem total_pos (B : VlasovBackground) (r : Settings) (e : LocalEdge P)
    (ht : t ∈ Icc 0 P.t₁) : 0 < total B r e t := by
  unfold total
  split
  · exact H.allot B r.ψ e
  · exact (H.prefix_pos B r e ht).trans_le (retain ..)

theorem real_end (B : VlasovBackground) (r : Settings) (e : LocalEdge P) :
    realMass B r e P.t₁ = weight e B.T r.Tbar r.A := (H.omega B r e).right

theorem gain_bounds (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (t : ℝ) :
    gain B r e t ∈ Icc 1 (ceiling P.N e.initialScale) :=
  factor_bounds _ _ _ (by linarith [H.n₃]) (H.pos e) (min_le_left ..)

end Setup

end Passages.Graph
end
end CoulombR12
