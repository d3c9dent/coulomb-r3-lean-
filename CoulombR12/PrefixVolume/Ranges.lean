import CoulombR12.PrefixVolume.Projection

/-! A two-particle range bound from the two-component bulk comparison at each pin. -/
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

def Bounded (w : Coordinates.Range) (cal₀ : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {H : Full n} {β : ℝ} {i : ℕ},
    Eligible w cal₀ A Λ β d M ε D Z i H hn hc →
    ∀ i j : Fin n, i ≠ j → ∀ t ∈ Icc 0 P.t₁, Ranges P B A.A w.β i j t

theorem bounded (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M ε D Z : ℝ) (n : ℕ) : Bounded w cal A Λ d M ε D Z n := by
  intro P hn hc H β r x i j ne t ht
  obtain ⟨Ω,meas,S,o,s,y⟩ := x.input.prior.data
  have e := y.physical.2.2.2.1
  subst s
  exact embed_pair y.physical hn A.ap y.bulk.2.1 ne ht

namespace Presented
include r₁

lemma size : 3 ≤ (n:ℝ) := by
  obtain ⟨hn,_⟩ := r₁.pay.2
  exact_mod_cast hn

lemma ends : P.t₁ ≤ B.T := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  exact h.data.stop

lemma range (bound : Bounded w cal₀ A Λ d M ε D Z n) (o : Orientation q)
    (j : Ed q) (s : ℝ) (u : s ≤ P.t₁) :
    Ranges P B A.A w.β (o.child j) (o.father j) (pin s) := by
  obtain ⟨_,_,_,h,_⟩ := r₁.pay
  exact bound h _ _ (o.ne j) _ ⟨le_max_right ..,max_le u r₁.physical_copy.nn⟩

lemma runs (t : ℝ) (h : t ≤ P.t₁) :
    TreeVolume.motion (history P 0,t) = history P (max t 0) :=
  TreeVolume.motion_true r₁.physical_copy (r₁.ends.trans B.hT_le_one) t h

lemma actual_price (e : τ (history P 0) = P.t₁) (o : Orientation q) (j : Ed q)
    (h : v j ≤ P.t₁) :
    priceAt B A τ o j (history P 0,v) =
      ENNReal.ofReal P.N⁻¹ * rate P.N A.Tbar (blockLen B.T P.N) A.A P.t₁
        (pre (v j,truth o v P j)) := by
  simp only [priceAt,Volume.density,e,TreeVolume.samplePin,r₁.runs _ h,truth,Restoration.segment,
    pre_cast,r₁.physical_copy.size]
  rfl

lemma late_price (e : τ (history P 0) = P.t₁) (o : Orientation q) (j : Ed q)
    (h : P.t₁ < v j) : priceAt B A τ o j (history P 0,v) = 0 := by
  have s := r₁.physical_copy.nn.trans_lt h
  simp [priceAt,Volume.density,e,TreeVolume.samplePin,rate,mem_Icc,mem_Ioc,not_le.mpr s,not_le.mpr h]

end Presented

end
end CoulombR12.PrefixVolume
