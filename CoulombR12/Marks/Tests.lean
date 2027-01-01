import CoulombR12.Marks.Early
import CoulombR12.Marks.Secondary
import CoulombR3.Section2.SyncQuant
import CoulombR3.Section2.PrefixMass

/-! The five additional physical tests. These are evaluated with
the original physical masses throughout. They use closed thresholds. -/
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
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {Λ : Finset ℝ} {ν ε x : ℝ}

def wt (e : LocalEdge P) (T Tbar A t : ℝ) := (e.omega T Tbar A).real (Iic t)
def top (e : LocalEdge P) (t : ℝ) := peak P.N e.initialScale (Repeat.radius e) t
def again (e : LocalEdge P) (ℓ t : ℝ) := second P.N e.initialScale (Repeat.radius e) t ℓ
def neighbor (e : LocalEdge P) (T Tbar A x t : ℝ) :=
  ∃ f : LocalEdge P, e.Adj f ∧ x ≤ wt f T Tbar A t
def large (e : LocalEdge P) (T Tbar A x t : ℝ) :=
  x ≤ e.initialScale * wt e T Tbar A t ∨ neighbor e T Tbar A x t

def onMark (e : LocalEdge P) (T Tbar A ψ ℓ : ℝ) (Λ : Finset ℝ) (t : ℝ) :=
  large e T Tbar A (P.N^(100*ψ)) t ∨
  ∃ ν ∈ Λ, P.N^(2*ν) ≤ top e t ∧ P.N^(-3*ν/2) ≤ again e ℓ t

def noMark (e : LocalEdge P) (T Tbar A ψ ℓ t : ℝ) :=
  (large e T Tbar A (P.N^(ψ/2)) t ∧ P.N^(-ψ/40) ≤ again e ℓ t) ∨
  (P.N^(ψ/1000) ≤ top e t * again e ℓ t) ∨
  (neighbor e T Tbar A (P.N^(ψ/2)) t ∧ P.N^(-4*(ψ/1000)) ≤ top e t * again e ℓ t)

def occurs (B : VlasovBackground) (Tbar A ψ ε : ℝ) (Λ : Finset ℝ) (e : LocalEdge P) (t : ℝ) :=
  (marked B ψ e ∧ onMark e B.T Tbar A ψ (cell B.T B.L0) Λ t) ∨
  (¬marked B ψ e ∧ signal B e t ≤ ε * e.initialScale ∧ noMark e B.T Tbar A ψ (cell B.T B.L0) t)

def prior (B : VlasovBackground) (P : GroupSystem n) (Tbar A ψ ε : ℝ) (Λ : Finset ℝ) :=
  ∀ v ∈ Ico 0 P.t₁, ∀ e : LocalEdge P, ¬ occurs B Tbar A ψ ε Λ e v

theorem trace (h0 : P.t₀ = 0) (e : LocalEdge P) :
    Trace P.N e.initialScale (Repeat.radius e) P.t₁ := by
  have x := Repeat.regular e h0 le_rfl
  have p : 0 ≤ P.t₁ := h0 ▸ P.ht
  exact ⟨P.hN,P.qScale_pos_of_r_pos (x.pos 0 (left_mem_Icc.mpr p)),p,x.cont,x.pos⟩

theorem wt_cont (h0 : P.t₀ = 0) (hT : 0 < T) (ht : 0 < Tbar) (a : 0 < A) (n₃ : 3 ≤ P.N)
    (e : LocalEdge P) :
    Continuous (wt e T Tbar A) ∧ wt e T Tbar A P.t₁ = weight e T Tbar A := by
  have g := Sync.omega_law e h0 hT ht a n₃
  let := g.finite
  let := g.null
  exact ⟨PrefixMass.cdf _,g.right⟩

theorem Data.wt_left (H : Data B S w s P β γ A C Tbar) (n₃ : 3 ≤ P.N) (e : LocalEdge P) :
    Tendsto (wt e B.T Tbar A) (𝓝[<] P.t₁) (𝓝 (weight e B.T Tbar A)) := by
  have a := wt_cont H.physical.2.2.1 B.hT H.bp H.ap n₃ e
  rw [← a.2]
  exact (a.1.tendsto P.t₁).mono_left nhdsWithin_le_nhds

end Passages.Marks
end
end CoulombR12
