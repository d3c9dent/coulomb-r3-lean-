import CoulombR12.VolumeDetails.Ratios

/-! Pointwise payment of weak, marked and restored edges before averaging over representatives. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VolumeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open PrefixVolume
open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Volume
open FixedCoordinates (Prepared Prefix Measurements)
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open Coordinates.Range (Scene Order Branch Mode)
variable {n k b i j : ℕ} {α σ D Z d M K₀ ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {δ : Bool}
    {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration B} {q : Branch H} {m : Mode H}
    {x y z : H.verts} {η s C : ℝ}
open TreeVolume (Ed Times label project putTimes put_eq put_out put_back on_paths changeSet
  change_off change_tracks buffer scene)
variable {v : Times q}
open Restoration (ReadSame read_eq observed Close castPin)
open TreeVolume (Orientation Rows Extra Fixed Cell split cells neighbouring truth preserves
  measurements firm cell)
variable {o : Orientation q} {r : Rows q x}
    {z₀ z₁ : Phases H.verts} {a₀ : State n} {l : Extra q x → Cell}
open TreeVolume (Raw Fits Related align clocks adjust lost decode cast_zero datum decode_preserves rows)
set_option maxRecDepth 4096

variable {use : Set (Ed q)}
open TreeVolume (Config pack pack_measurable chargePins charged integrate density_pi measurable_tensor)
variable {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}
    {τ : State n → ℝ} {μ₀ : Ed q → Measure ℝ}
variable {Ω : State n → Ed q → Measure ℝ} {p : Ed q → State n × ℝ → ℝ≥0∞}
open TreeVolume (Ranges spanR infR boundsR embed_pair pre rate pre_cast rate_sub
  mark_of_ranges free bridge surcharge charge expense charges cell_near)
open Restoration (deleted_bill)
open Coordinates.Range (Given)
open CoulombR3.Section4.Marginal (trial)
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}
variable {L : Shell q} {j₀ : Ed q} {W : Ed q → State n → ℝ}

include r₁

/-- The pointwise tree inequality, for one selection of time densities
valid simultaneously on every related bridge cube. -/
theorem pointwise (sl : Dates.Slots w Λ d) (mt : Measurable τ)
    (atStop : τ (history P 0) = P.t₁)
    (ev : Actual B A w i M q Ω hn hc) (sh : OnShell L F₀ hn hc)
    (lo : Scales.maximum w ≤ η) (hu : η ≤ 1/18)
    (tr : TraceOK w B A n)
    (cover : ∀ z, Related o x use v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P z →
      Volume.weak B A q F₀ hn hc * f (history P 0,v) ≤ g (pack v z)) :
    ∃ p : Ed q → ℝ → ℝ≥0∞,
      (∀ j, Measurable (p j) ∧ Ω (history P 0) j = (clock q j).withDensity (p j)) ∧
      ∀ z, Related o x use v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P z →
        f (history P 0,v) * (∏ j, p j (v j)) ≤
        (ENNReal.ofReal (n:ℝ)⁻¹ ^ Fintype.card (Ed q) *
          bridgeCost w B A n η ^ TreeVolume.bridges q) * g (pack v z) *
            ∏ j, Volume.tariff w cal₀ A η L F₀ j (v j,z.1 j) := by
  obtain ⟨p,l⟩ := densities r₁ sl mt atStop o ev sh
  refine ⟨p,fun j => ⟨(l j).1,(l j).2.1⟩,?_⟩
  intro z rel
  have m := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => (l j).2.2 (v j))
  have c := Finset.prod_le_prod (s:=Finset.univ) (fun j _ =>
    r₁.cost lo hu (bounded w cal₀ A Λ d M ε D Z n) tr atStop sh rel j)
  rw [Finset.prod_mul_distrib,charges] at c
  simp only [bill,Finset.prod_mul_distrib] at m
  have e : weakFactor B A τ o Ω F₀ (history P 0) = Volume.weak B A q F₀ hn hc :=
    r₁.weak_eq atStop o ev
  unfold weakFactor at e
  rw [e] at m
  apply (mul_le_mul_right m (f (history P 0,v))).trans
  rw [← mul_assoc,mul_comm (f _)]
  exact (mul_le_mul' (cover z rel) c).trans_eq (by unfold expense; ring)

end
end CoulombR12.VolumeDetails
