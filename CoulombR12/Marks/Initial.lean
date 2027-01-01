import CoulombR12.Marks.Scale

/-! Marks in initial phase coordinates. The reference flights and the
speed scale, including its potential term, are fixed before stopping. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}

def start (P : GroupSystem n) (i : Fin n) : PhasePoint := (P.x i 0,P.v i 0)

def gap (x y : PhasePoint) := ‖x.1-y.1‖ + ‖x.2-y.2‖
def speed (N : ℝ) (x y : PhasePoint) :=
  min 1 (gap x y + (Real.sqrt (N*‖x.1-y.1‖))⁻¹)
def cutoff (N ψ : ℝ) := N^(-(1/3:ℝ)+10*ψ)
def visit (B : VlasovBackground) (N Q ψ : ℝ) (x y : PhasePoint) (t : ℝ) :=
  t ∈ Icc 0 B.T ∧ ‖(B.Φ t x).1 - (B.Φ t y).1‖ ≤ wide N ψ Q

def valid (N ψ : ℝ) (x y : PhasePoint) :=
  cutoff N ψ < speed N x y → speed N x y / 2 ≤ gap x y

def mark (B : VlasovBackground) (N ψ : ℝ) (x y : PhasePoint) :=
  let Q := speed N x y
  Q ≤ cutoff N ψ ∨
    (cutoff N ψ < Q ∧ Q/2 ≤ gap x y ∧
      ∃ t u : ℝ, visit B N Q ψ x y t ∧ visit B N Q ψ x y u ∧ cell B.T B.L0 / 2 ≤ |t-u|)

def touch (B : VlasovBackground) (ψ : ℝ) (e : LocalEdge P) :=
  visit B P.N e.initialScale ψ (start P e.left) (start P e.right)

def marked (B : VlasovBackground) (ψ : ℝ) (e : LocalEdge P) :=
  mark B P.N ψ (start P e.left) (start P e.right)

def ordinary (ψ : ℝ) (e : LocalEdge P) :=
  valid P.N ψ (start P e.left) (start P e.right)

theorem init (hP : IsPhysicalSystem B S w s P) (i : Fin n) : start P i = S.Z i w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,x,v⟩ := hP
  exact Prod.ext (x i) (v i)

theorem initial_speed (e : LocalEdge P) :
    speed P.N (start P e.left) (start P e.right) = e.initialScale := rfl

theorem eligible {e : LocalEdge P} (off : ¬marked B ψ e) : cutoff P.N ψ < e.initialScale :=
  lt_of_not_ge (fun h => off (Or.inl h))

theorem single {e : LocalEdge P} (ok : ordinary ψ e) (off : ¬marked B ψ e)
    (a : touch B ψ e t) (b : touch B ψ e u) : |t-u| < cell B.T B.L0 / 2 := by
  have l := eligible off
  exact lt_of_not_ge fun g => off (Or.inr ⟨l,ok l,t,u,a,b,g⟩)

theorem coincide {m : ℕ} {P' : GroupSystem m} {e : LocalEdge P} {f : LocalEdge P'}
    (h : P.N = P'.N) (l : start P e.left = start P' f.left)
    (r : start P e.right = start P' f.right) : e.initialScale = f.initialScale := by
  rw [← initial_speed,← initial_speed f,h,l,r]

theorem same_visits {m : ℕ} {P' : GroupSystem m} {e : LocalEdge P} {f : LocalEdge P'}
    (h : P.N = P'.N) (l : start P e.left = start P' f.left)
    (r : start P e.right = start P' f.right) : touch B ψ e = touch B ψ f := by
  unfold touch
  rw [coincide (e:=e) (f:=f) h l r,h,l,r]

end Passages.Marks
end
end CoulombR12
