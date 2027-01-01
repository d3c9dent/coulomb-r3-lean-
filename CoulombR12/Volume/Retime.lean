import CoulombR12.Volume.Project
import CoulombR12.Moments.Spare

/-! Assign an additional free time. The path variation increases by at most 2T. -/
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

variable {q₁ : Order H} {e : Sym2 H.verts}

lemma change_one (u : Response.Record w B A M K₀ d Z k b i hn hc q₁ t t₀ F₀ S₀ δ)
    (a : Dates.Ready cal A w.p Λ d M P) (no : embedEdge H e ∉ q₁.paths)
    (l : Moments.ExtraDate B A w i (edge H hn hc e) s) :
    Response.Record w B A M K₀ d Z k (b+1) i hn hc q₁
      (update t (embedEdge H e) s) t₀ F₀ S₀ δ := by
  obtain ⟨J,τ,b₀,hi,sy,req,m,dt,eq,onF,see⟩ := u.time.dates
  refine ⟨u.gen,u.dist,u.main,⟨?_,J,τ,b₀,hi,sy,req,m,dt,?_,?_,?_⟩,u.roots,u.extra⟩
  · let t' := update t (embedEdge H e) s
    have lim (j) (h : j ∈ H.edgeSet) : t j ≤ B.T ∧ t' j ≤ B.T := by
      have y := (u.times a j h).trans a.stop
      refine ⟨y,?_⟩
      unfold t'
      by_cases z : j = embedEdge H e
      · rw [z,update_self]; exact l.1.2.trans a.stop
      rw [update_of_ne z]
      exact y
    have h := change_tracks u.tracks {embedEdge H e} B.hT.le lim
      (fun j _ v => update_of_ne (by simpa using v) _ _)
    have r : w.variation Z k b + 2*({embedEdge H e} : Finset _).card =
        w.variation Z k (b+1) := by
      simp only [Coordinates.Range.variation,Pins.variationCap,Pins.shifts,Finset.card_singleton]
      push_cast
      ring
    rwa [r] at h
  · intro j m
    rw [update_of_ne (show j ≠ embedEdge H e from fun v => no (v ▸ m))]
    exact eq m
  · intro j m
    by_cases z : j = e
    · subst j; rw [update_self]; exact Or.inr l
    rw [update_of_ne ((embed_inj H).ne z)]
    exact onF _ m
  intro j m
  by_cases z : j = embedEdge H e
  · subst j; rw [update_self]; exact Or.inr (Or.inr l.1)
  rw [update_of_ne z]
  exact see j m

lemma project_one (q : Branch H) (t : Pins.Times n) (j : Ed q) (s : ℝ) :
    project q (update t (label q j) s) = update (project q t) j s := by
  funext e
  change update t (label q j) s (label q e) = _
  by_cases g : e = j
  · subst e; rw [update_self,update_self]
  rw [update_of_ne ((TreeVolume.label_injective q).ne g),update_of_ne g]
  rfl

end
end CoulombR12.Volume
