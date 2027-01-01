import CoulombR12.PrefixVolume.Investment
import CoulombR12.PrefixVolume.Admission
import CoulombR3.Section3.CoarseCost

/-! Borel restrictions on both sides of the change of variables. Only the initial density contributes to the factor raised to k(H)+1. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

variable {W₀ : Set (Config (Ed q))}

theorem by_zero {X : Type} [MeasurableSpace X] {s : Set X} {f : X → ℝ≥0∞}
    (hs : MeasurableSet s) (hf : Measurable (s.domRestrict f)) :
    Measurable (s.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hs
  · have h : s.domRestrict (s.indicator f) = s.domRestrict f := by
      funext x
      exact indicator_of_mem x.property f
    rw [h]
    exact hf
  have h : sᶜ.domRestrict (s.indicator f) = fun _ => 0 := by
    funext x
    exact indicator_of_notMem x.property f
  rw [h]
  exact measurable_const

theorem trim (B : VlasovBackground) (Ω : State n → Ed q → Measure ℝ)
    (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞) :
    payment B Ω R (R.indicator f) = payment B Ω R f := by
  have e : R.indicator (R.indicator f) = R.indicator f := by
    funext x
    by_cases h : x ∈ R <;> simp [h]
  unfold payment
  rw [e]

theorem vertices (span : q.tree ≤ H.coe) (tree : q.tree.IsTree) :
    Fintype.card H.verts ≤ H.edgeSet.ncard + 1 := by
  have c := (isTree_iff_connected_and_card.mp tree).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
  rw [← c]
  exact Nat.add_le_add_right (TreeVolume.tr_count span).2 _

/-- The functions need only be measurable on the two prescribed Borel
sets. The input may be empty, in which case no connectedness evidence is
needed to replace the exponent by k(H)+1. -/
theorem Geometry.restricted (a : Geometry w cal₀ A Λ β d M ε D Z k b n)
    (lo : Scales.maximum w ≤ η) (hu : η ≤ 1/18) (sl : Dates.Slots w Λ d)
    (tr : TraceOK w B A n)
    (mt : Measurable τ) (mr : MeasurableSet R) (mw : MeasurableSet W₀)
    (mp : Measurable (R.domRestrict f)) (mg : Measurable (W₀.domRestrict g))
    (root : q.order.z x = x)
    (g₀ : Accepted w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R
      (R.indicator f) (W₀.indicator g)) :
    payment B Ω R f ≤ cap B ^ (H.edgeSet.ncard+1) * price w B Z k b *
      (expense q (bridgeCost w B A n η) *
        ∫⁻ z in W₀, g z ∂((Measure.pi (laws w cal₀ A η L F₀)).prod volume)) := by
  rcases R.eq_empty_or_nonempty with h | ⟨⟨y,v⟩,hv⟩
  · simp [h,payment]
  obtain ⟨_,_,_,_,_,r,_⟩ := g₀ y v hv
  have count := vertices r.span.2.1 r.span.2.2
  have p := a.invest lo hu sl tr mt mr (by_zero mr mp) (by_zero mw mg) root g₀
  rw [trim,TreeVolume.integrate,lintegral_indicator mw] at p
  exact p.trans (mul_le_mul_left (mul_le_mul_left (pow_le_pow_right₀ (cap_nn B) count) _) _)

end
end CoulombR12.PrefixVolume
