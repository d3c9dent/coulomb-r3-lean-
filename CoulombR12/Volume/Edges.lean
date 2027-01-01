import CoulombR12.Volume.Trace

/-! Sample-independent rates and the tightened bridge density. The bridge cost has exponent 12η once per bridge. -/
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

def basicPin (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (n : ℕ) :=
  free n (infR B w.β) (spanR B w.β) A.Tbar B.T A.A
def bridgePin (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (n : ℕ) (η : ℝ) :=
  bridge n η (spanR B w.β) A.Tbar B.T
def bridgeCost (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (n : ℕ) (η : ℝ) :=
  ENNReal.ofReal (surcharge n η B.T A.Tbar (spanR B w.β) A.A)

namespace Realizes
include r₁

lemma free_edge (bound : Bounded F w cal₀ A Λ d M ε D Z n) (r : τ (history P 0) = P.t₁)
    (o : Orientation q) (j : Ed q) :
    priceAt F.base A τ o j (history P 0,v) ≤
      ENNReal.ofReal (n:ℝ)⁻¹ * basicPin w F.base A n (v j,truth o v P j) := by
  rcases le_or_gt (v j) P.t₁ with l|l
  · have p := (r₁.range bound o j _ l).phase
    rw [r₁.actual_price r o j l, basicPin,free,← r₁.physical_copy.size]
    simp only [truth,Restoration.segment,pre_cast]
    erw [ite_eq_left p]
    apply mul_le_mul_right
    exact rate_sub _ _ r₁.ends _
  rw [r₁.late_price r o j l]; exact bot_le

lemma lost_edge (lo : Scales.maximum w ≤ η) (hu : η ≤ 1/18) (bound : Bounded F w cal₀ A Λ d M ε D Z n)
    (p : TraceOK w F.base A n) (r : τ (history P 0) = P.t₁)
    (h : Related o x use v c (boxScaleP0 n η) P z₂)
    (j : Ed q) (a : lost q j) :
    priceAt F.base A τ o j (history P 0,v) ≤
      TreeVolume.charge q (bridgeCost w F.base A n η) j *
      bridgePin w F.base A n η (v j,z₂.1 j) := by
  rcases le_or_gt (v j) P.t₁ with l|l
  · have s := r₁.physical_copy.size
    have pn := r₁.size
    have mark := mark_of_ranges (by rwa [s]) (r₁.range bound o j _ l)
    rw [s] at mark
    have d₀ := (top_pos w).le.trans lo
    have b := (radius_small (by linarith : 1 ≤ (n:ℝ)) d₀ hu).2
    have ne := cell_near (by apply boxScaleP0_pos; linarith) (h.free j a)
    have d := r₁.bridge_floor bound p lo o j a l
    rw [r₁.actual_price r o j l,s,TreeVolume.charge,ite_eq_left a,mul_assoc]
    simp only [truth,Restoration.segment,pre_cast]
    apply mul_le_mul_right
    exact mark.bridge_cost r₁.ends F.base.hT A.tp A.ap d₀ d b ne
  rw [r₁.late_price r o j l]; exact bot_le
end Realizes

end
end CoulombR12.Volume
