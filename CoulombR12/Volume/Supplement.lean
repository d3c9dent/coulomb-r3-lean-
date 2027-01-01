import CoulombR12.Volume.Theorem
import CoulombR12.Volume.StarPayment

/-! R12 extra measurement variant of p:vol. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Volume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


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
    {F : FlowData α σ} {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration F.base} {q : Branch H} {m : Mode H}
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
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}
variable {L : Shell q} {j₀ : Ed q} {W : Ed q → State n → ℝ}

lemma Admitted.one_more (j : Ed q) (U : Set ℝ) (off : ¬tagged F₀ q j)
    (live : Admitted F w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R f g) :
    payment F.base (induced A τ o j U Ω) R f ≤
      ENNReal.ofReal (A.A*Real.log n) * payment F.base Ω R f := by
  apply marginal (i:=i) (w:=w) (Λ:=Λ) (M:=M) (d:=d) (cal:=cal₀)
  intro y v t
  obtain ⟨P,hn,hc,rfl,atStop,r,_,ev,_⟩ := live y v t
  obtain ⟨_,_,_,h,_⟩ := r.pay
  exact ⟨P,hn,hc,rfl,atStop,r.physical_copy,h.data,mt (r.tags hn hc j).mpr off,ev⟩

/-- The supplementary pin may carry full D-star or any restriction, in particular
the positive-time part. The error from changing the date is handled by Realizes.retime. -/
theorem vol_extra (F : FlowData α σ) (cal : Calibration F.base)
    (p : Scales.Tiny w ε) (delta : w.δ' ≤ w.p.deltaStar) (tiny : w.γ < Scales.maximum w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A → A.A ≤ a₀ →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n →
    ∀ {β η : ℝ} {i : ℕ} {H : Full n} {q : Branch H} {m : Mode H} {δ : Bool}
      {o : Orientation q} {x : H.verts} {use : Set (Ed q)} {u : Times q → H.verts → ℝ}
      {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {L : Shell q}
      {τ : State n → ℝ} {Ω : State n → Ed q → Measure ℝ} {R : Set (State n × Times q)}
      {f : State n × Times q → ℝ≥0∞} {g : Config (Ed q) → ℝ≥0∞},
    ∀ (j : Ed q) (U : Set ℝ), ¬tagged F₀ q j →
    Scales.maximum w ≤ η → η ≤ 1/18 → Measurable τ → MeasurableSet R →
    Measurable f → Measurable g → q.order.z x = x →
    Admitted F w cal A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R f g →
    payment F.base (induced A τ o j U Ω) R f ≤ ENNReal.ofReal (A.A*Real.log n) *
      (cap F.base ^ Fintype.card H.verts * price w F.base Z k b *
      (expense q (bridgeCost w F.base A n η) * integrate (laws w cal A η L F₀) g)) := by
  filter_upwards [proposition_vol F cal p delta tiny] with Z z D dp du k b
  obtain ⟨a,pos,ok⟩ := z D dp du k b
  refine ⟨a,pos,?_⟩
  intro A reg h Λ d M sl hm
  filter_upwards [ok A reg h sl hm] with n y term β η i H q m δ o x use u F₀ S₀ L τ Ω R f g
    j U off lo hu mt mr mp mg root live
  exact (live.one_more j U off).trans
    (mul_le_mul_right (y term lo hu mt mr mp mg root live) _)

end
end CoulombR12.Volume
