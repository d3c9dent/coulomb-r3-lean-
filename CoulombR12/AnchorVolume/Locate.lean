import CoulombR12.AnchorVolume.Source

/-! The old root is localized by the same comparison flight for all witnesses with the specified new variables. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Anchor.Model (smallVelocity smallVelocity_m)
open VelocityTest (area area_fin)
open Restoration (R Rp)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {N M Y Z C H A D L κ ξ ψ ρ η μ χ δ σ ε Q W S u s t r b a T : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V} {i : I}
  {ν : I → Measure RoughPin} {J K₁ K₂ v₀ : ℝ≥0∞}
  {E : Set (Config I × PhasePoint)} {g : (I → RoughPin) × PhasePoint → ℝ≥0∞}
  {p : I → RoughPin} {j : RoughPin} {q : Config I}

open AnchorFlight (Setup Peak date motion Board fee estimate measured board paper_sizes)
open CoulombR12.Tree (μ₀ μ₁)
variable {U₀ : Passages.Graph.Settings} {U : RoughSpatialField} {clock : (I → RoughPin) → ℝ}

variable [Fintype V] [DecidableEq V] [Fintype I] {f : Anchor.Frame G I}

theorem locate (g₀ : Board w cal U₀.A Z M μ₁ (U₀.ψ/1000) μ₀ n m)
    (card : Fintype.card V ≤ m) (mp : 0 ≤ M) (wide : 2*w.p.lam ≤ μ₀)
    (fld : Kick.FieldOnInterval B U) (live : ∀ q z, (q,z) ∈ E → Witness w cal U₀ Z M Q n f clock q z) :
    Localization f.slot E (1+Z) (width cal Z * Q) (1+fee cal M m) (R (2*μ₁) n) := by
  constructor
  · intro q z hz
    obtain ⟨P,e,φ,Λ,d,m₀,r,off,a,ht,hb,q₁,_⟩ := live q z hz
    obtain ⟨_,h,_⟩ := measured r mp wide off a.large ht hb
    exact speed a g₀.zn h q₁
  · rintro q z ⟨c,hc,hz⟩
    obtain ⟨P,e,φ,Λ,d,m₀,r,off,a,ht,hb,_,eq,_⟩ := live q c hc
    obtain ⟨_,h,_⟩ := measured r mp wide off a.large ht hb
    refine (norm_le_norm_sub_add z c).trans (add_le_add (hz.trans g₀.small) ?_)
    rw [eq]
    exact (norm_fst_le (recorded P e.left e.right (date f q.1))).trans (a.source h.date)
  intro p z
  let X := motion f cal Z n p z
  refine ⟨f.walkOnInterval B U X p f.layout.root (clock p),?_⟩
  rintro x ⟨c,hc,hz⟩
  obtain ⟨P,e,φ,Λ,d,m₀,r,off,a,ht,hb,_,eq,ht',hx⟩ := live (p,x) c hc
  rw [eq] at hz
  obtain ⟨_,h,qp⟩ := measured r mp wide off a.large ht hb
  have close := (estimate a g₀ card h qp fld hz).close f.layout.root _ ht'
  rw [norm_sub_rev] at close
  rw [add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hx close)

def price (cal : Calibration B.toVlasovBackground) (Z M : ℝ) (m : ℕ) :=
  unitPrice B (1+Z) (1+fee cal M m) (width cal Z)

omit [Fintype V] [DecidableEq V] [Fintype I] in
lemma finite (cal : Calibration B.toVlasovBackground) (Z M : ℝ) (m : ℕ) :
    price cal Z M m ≠ ⊤ := by
  unfold price unitPrice
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (area_fin _)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end
end CoulombR12.AnchorVolume
