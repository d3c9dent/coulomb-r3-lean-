import CoulombR12.ExteriorBounds.Prefactor
import CoulombR12.ExteriorBounds.Solve

/-! Selection and factorial thresholds for the two exterior sums with a graph strength chosen after the path budget. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

def repeatsMax (w : Coordinates.Range) : ℕ := ⌈40/w.σ⌉₊

def rules (T : Twin P Q) (w : Coordinates.Range) (B : VlasovBackground) (A : Settings)
    (H : Full n) (D₀ : ℝ) : Rules (Fin n) :=
  ⟨H, flags B A.ψ (l T),regular T B w A,⌈D₀*Real.log n⌉₊,repeatsMax w,w.K,w.g,w.δ⟩

def PreparedAt (w : Coordinates.Range) (ζ D₀ Z ε N : ℝ) :=
  ∀ {U : Type} [Fintype U] {m : ℕ} (hm : 0 < m) (F : Finset (Sym2 U)) (H : Support U)
    (v : Sym2 U → ℝ), (∀ e, 0 < v e) → ∀ (wl : Sym2 U → Fin m → ℝ),
    (∀ e l, 0 ≤ wl e l) → (∀ e, ∑ l, wl e l = v e) →
    Selected w.K w.g w.R w.δ w.α ε ζ D₀ Z N F H v wl → ∀ reg M,
    Prepared ⟨H,F,reg,⌈D₀*Real.log N⌉₊,M,w.K,w.g,w.δ⟩ w.R N D₀ ε w.α v
      (supportMass hm N ζ (Exterior.cutoff w.R (repeatsMax w) (Lag.length w)) v wl)

structure SummableAt (w : Coordinates.Range) (D : Calibration B)
    (C ε ζ D₀ Z a N : ℝ) : Prop where
  dp : 0 < D₀
  du : D₀ ≤ 1
  prep : PreparedAt w ζ D₀ Z ε N
  poly : (⌈D₀*Real.log N⌉₊:ℝ)*(w.R+1:ℝ)*startCost B.T a C N w.R (Lag.length w) ≤ N^ε
  fac : ∀ i ∈ Finset.Icc 1 ⌈D₀*Real.log N⌉₊,
    extWeightB w.R (base D C) 1 a (Real.log N) D₀ B.T i ≤
      N^(if ⌈D₀*Real.log N⌉₊ ≤ i then (-40:ℝ) else ε)
  absorb : Absorb w.δ ε w.α w.σ N

lemma tiny (p : Scales.Tiny w ε) : ε < 1 ∧ 2*ε < w.ζ := by
  have e := p.2.2.trans_le (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))
  constructor <;> linarith [w.upper,w.hu',p.1]

theorem summable (p : Scales.Tiny w ε) (D : Calibration B) (cp : 0 < C) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → D₀ ≤ 1 →
      ∃ Amax : ℝ, 0 < Amax ∧ ∀ a : ℝ, 0 < a → a ≤ Amax →
        ∀ᶠ n : ℕ in atTop, SummableAt w D C ε w.ζ D₀ Z a n := by
  have s : 0 ≤ Exterior.cutoff w.R (repeatsMax w) (Lag.length w) := by
    unfold Exterior.cutoff
    positivity
  have b : 0 < base D C := by unfold base; positivity
  have j : min w.α w.σ < 1 := (min_le_right ..).trans_lt (by linarith [w.upper,w.hu'])
  filter_upwards [prepare w.hk w.hd (w.hd'.trans w.hu) w.ha p.1 (tiny p).2 s w.ar]
    with Z z D₀ dp du
  let E := 1*B.T*base D C*Real.exp (244/D₀)
  have ep : 0 < E := by unfold E; positivity [B.hT]
  refine ⟨(ε/2)/E,by positivity [p.1],?_⟩
  intro a ap al
  have small : 1*B.T*base D C*a*Real.exp (244/D₀) ≤ ε/2 := by
    have u := (le_div_iff₀ ep).mp al
    unfold E at u
    linarith
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
  filter_upwards [z D₀ dp,ExteriorBounds.count (T:=B.T) p.1 dp ap cp w.R (Lag.length w),
    factorial_pay p.1 (tiny p).1.le dp B.hT.le ap b.le w.R small,
    exterior_absorption (w.hd'.trans w.hu) p.1 p.2.2 j] with N r q f a
  exact ⟨dp,du,@r,q,f,a⟩


end
end CoulombR12.ExteriorBounds
