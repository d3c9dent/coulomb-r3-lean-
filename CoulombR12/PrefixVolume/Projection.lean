import CoulombR12.Volume.Supplement
import CoulombR12.BridgeEstimates.Theorem

/-! Project the prescribed measurements to the tree clocks on arbitrary physical prefixes. -/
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

/-- The individual data needed for the change of variables. Neither the
endpoint nor the arbitrary external coordinates are differentiated. -/
structure Eligible (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z : ℝ) (i : ℕ) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop extends
    Prepared w cal A Λ β d M ε D Z i H hn hc where
  clear : ExteriorResponse.Untriggered w B A (labels hn hc)

def Presented (w : Coordinates.Range) (cal₀ : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ)
    (k b i : ℕ) (q : Branch H) (m : Mode H) (δ : Bool) (v : Times q)
    (t₀ : H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts)) (P : GroupSystem n) :=
  ∃ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (t : Pins.Times n),
    Eligible w cal₀ A Λ β d M ε D Z i H hn hc ∧
    Ordering.Result w B A k i hn hc m q ∧
    project q t = v ∧
    Response.Record w B A M (Outer.constant cal₀ A M) d Z k b i hn hc q.order t t₀ F₀ S₀ δ

namespace Presented
variable (u : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
include u

lemma sound : q.order.Sound w := by
  obtain ⟨_,_,_,_,g,_⟩ := u
  exact g.gen.sound

lemma physical_copy : Physical P := by
  obtain ⟨_,_,_,r,_⟩ := u
  exact r.toPrepared.physical

lemma span : q.order.forest ≤ q.tree ∧ q.tree ≤ H.coe ∧ q.tree.IsTree := by
  obtain ⟨_,_,_,_,g,_⟩ := u
  exact ⟨g.sub.1,g.sub.2,g.tree⟩

lemma number : q.order.π.omitted.card ≤ 2*w.g := by
  exact_mod_cast u.sound.drop.size

theorem pay :
    (scene q i v t₀ F₀ S₀).Legal w ∧ ∃ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
      Eligible w cal₀ A Λ β d M ε D Z i H hn hc ∧
      Response.Record w B A M (Outer.constant cal₀ A M) d Z k (buffer w b) i
        hn hc q.order (putTimes q v) t₀ F₀ S₀ δ := by
  have ct : (changeSet q).card ≤ 2*w.g := Finset.card_image_le.trans u.number
  obtain ⟨hn,hc,t,r,g,h,f⟩ := u
  obtain ⟨J,τ,b₀,hi,sy,req,m,dt,eq,onF,all⟩ := f.time.dates
  obtain ⟨legal,_⟩ := g.gen.record.legal g.gen.sound i (putTimes q v) t₀ F₀ S₀
  have see (j) (_a : j ∈ H.edgeSet) : putTimes q v j = t j ∨ putTimes q v j = -2 := by
    by_cases e : j ∈ Set.range (label q)
    · obtain ⟨e,rfl⟩ := e
      exact Or.inl (put_back h _ e.property).symm
    exact Or.inr (put_out v j e)
  refine ⟨legal,hn,hc,r,f.gen,f.dist,f.main,⟨?_,J,τ,b₀,hi,sy,req,m,dt,
    (on_paths h g.sub.1).symm.trans eq,?_,?_⟩,f.roots,f.extra⟩
  case refine_2 =>
    intro e a
    rw [← put_back h _ (edgeSet_mono g.sub.1 a)]
    exact onF _ a
  case refine_3 =>
    intro j a
    rcases see j a with p|p
    · rw [p]; exact all _ a
    exact Or.inr (Or.inl p)
  have lim (j) (a : j ∈ H.edgeSet) : t j ≤ B.T ∧ putTimes q v j ≤ B.T := by
    have p := (f.times r.data j a).trans r.data.stop
    refine ⟨p,?_⟩
    rcases see j a with e|e <;> rw [e]
    · exact p
    linarith only [B.hT]
  have u := change_tracks f.tracks (changeSet q) B.hT.le lim (change_off h g.sub.1)
  intro l y a m
  refine (u l y a m).trans (mul_le_mul_of_nonneg_right ?_ B.hT.le)
  change w.variation Z k b + 2*(changeSet q).card ≤ w.variation Z k (buffer w b)
  have nn : ((changeSet q).card:ℝ) ≤ ((2*w.g:ℕ):ℝ) := by exact_mod_cast ct
  unfold Coordinates.Range.variation Pins.variationCap Pins.shifts TreeVolume.buffer
  push_cast at nn ⊢
  linarith only [nn]

end Presented

end
end CoulombR12.PrefixVolume
