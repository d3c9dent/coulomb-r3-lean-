import CoulombR12.Volume.Payment
import CoulombR12.Volume.Time
import CoulombR3.Section3.VolumeInvest
import CoulombR3.Section3.VolumeEdges

/-! Bounded ranges on actual stopped histories, including the sheared negative time pulse. -/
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

def Bounded (F : FlowData α σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {H : Full n} {β : ℝ},
    Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc →
    ∀ i j : Fin n, i ≠ j → ∀ t ∈ Icc 0 P.t₁, Ranges P F.base A.A w.β i j t

theorem bounded (F : FlowData α σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z : ℝ) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n → Bounded F w cal A Λ d M ε D Z n := by
  obtain ⟨_,_,_,_,n₀,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  filter_upwards [eventually_ge_atTop n₀] with n hn term P hn' hc H β x i j ne t ht
  obtain ⟨_,p,v,g⟩ := x.actual
  have e := (g.endpoint delta term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) p.val P.t₁ P := g.orbit
  obtain ⟨_,groups,_⟩ := ok n hn _ _ _ _ sys v.start.state v.start.sep v.start.probe e.tree e.arms
  exact embed_pair sys hn' A.ap groups ne ht

def priceAt (B : VlasovBackground) (A : Graph.Settings) (τ : State n → ℝ)
    (o : Orientation q) (e : Ed q) (p : State n × Times q) :=
  density B A.Tbar A.A τ (o.child e) (o.father e) (p.1,p.2 e)

namespace Realizes
include r₁

lemma size : 3 ≤ (n:ℝ) := by
  obtain ⟨hn,_⟩ := r₁.pay.2
  exact_mod_cast hn

lemma ends : P.t₁ ≤ F.base.T := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  exact h.data.stop

lemma range (bound : Bounded F w cal₀ A Λ d M ε D Z n) (o : Orientation q)
    (j : Ed q) (s : ℝ) (u : s ≤ P.t₁) :
    Ranges P F.base A.A w.β (o.child j) (o.father j) (pin s) := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  exact bound h _ _ (o.ne j) _ ⟨le_max_right ..,max_le u r₁.physical_copy.nn⟩

lemma runs (t : ℝ) (h : t ≤ P.t₁) :
    TreeVolume.motion (history P 0,t) = history P (max t 0) :=
  TreeVolume.motion_true r₁.physical_copy (r₁.ends.trans F.base.hT_le_one) t h

lemma actual_price (e : τ (history P 0) = P.t₁) (o : Orientation q) (j : Ed q)
    (h : v j ≤ P.t₁) :
    priceAt F.base A τ o j (history P 0,v) =
      ENNReal.ofReal P.N⁻¹ * rate P.N A.Tbar (blockLen F.base.T P.N) A.A P.t₁
        (pre (v j,truth o v P j)) := by
  simp only [priceAt,density,e,TreeVolume.samplePin,r₁.runs _ h,truth,Restoration.segment,
    pre_cast,r₁.physical_copy.size]
  rfl

lemma late_price (e : τ (history P 0) = P.t₁) (o : Orientation q) (j : Ed q)
    (h : P.t₁ < v j) : priceAt F.base A τ o j (history P 0,v) = 0 := by
  have s := r₁.physical_copy.nn.trans_lt h
  simp [priceAt,density,e,TreeVolume.samplePin,rate,mem_Icc,mem_Ioc,not_le.mpr s,not_le.mpr h]

end Realizes

end
end CoulombR12.Volume
