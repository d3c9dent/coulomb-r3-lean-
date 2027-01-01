import CoulombR12.Volume.Retime

/-! Free time variation in both size regimes, with no assumed exclusion of marks or hard edges. -/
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

structure Flexible (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M : ℝ) (n : ℕ) : Prop where
  small : Moments.Spare w cal A n
  lane : ∀ i ≤ w.g, ∀ {P : GroupSystem n}, Dates.Ready cal A w.p Λ d M P →
    NoStrictPhysicalLocalTests P (Scales.params w i) B.T A.Tbar A.A →
      Moments.Lane cal A w Λ d M i P

theorem flexible (cal : Calibration B) (A : Graph.Settings) (tol : A.ε = cal.tol)
    (sl : Dates.Slots w Λ d) (fine : w.p.nu < A.ψ/10^8) (hm : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, Flexible w cal A Λ d M n := by
  filter_upwards [Moments.all_lanes cal A tol sl fine hm,
    tendsto_natCast_atTop_atTop.eventually (Moments.spare cal A fine)] with n h f
  exact ⟨f,h⟩

include hn hc in
theorem support_date (r : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (f : Response.Record w F.base A M K₀ d Z k b i hn hc q.order t t₀ F₀ S₀ δ)
    (a : Flexible w cal₀ A Λ d M n) (j : Ed q) (keep : j.val ∈ q.order.forest.edgeSet)
    (np : j.val ∉ q.order.R.edgeSet)
    (weak : Moments.Minor w A (edge H hn hc j.val))
    (ht : s ∈ Dates.domain A (edge H hn hc j.val)) :
    Moments.ExtraDate F.base A w i (edge H hn hc j.val) s ∧
      Dates.mass F.base A (edge H hn hc j.val) ≤ P.N^(7/10:ℝ) := by
  have lane := a.lane i f.index r.data (r.tests _ f.index)
  have op : Moments.OpenEdge F.base A (Scales.params w i) (edge H hn hc j.val) := by
    rcases f.allowed lane j.val keep np with z|z
    · exact z.outside
    exact fun tag => (z.2.1 tag).elim
  exact Moments.supplementary lane (r.data.size.symm ▸ a.small) op weak ht

theorem Realizes.retime (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    (a : Flexible w cal₀ A Λ d M n) (j : Ed q) (keep : j.val ∈ q.order.forest.edgeSet)
    (np : j.val ∉ q.order.R.edgeSet) (no : label q j ∉ q.order.paths)
    (weak : Moments.Minor w A (edge H hn hc j.val))
    (ht : s ∈ Dates.domain A (edge H hn hc j.val)) :
    Realizes F w cal₀ A Λ β d M ε D Z k (b+1) i q m δ (update v j s) t₀ F₀ S₀ P ∧
    ¬Marks.marked F.base A.ψ (edge H hn hc j.val) ∧
    ¬Moments.matched F.base A (Scales.params w i) (edge H hn hc j.val) ∧
    Dates.mass F.base A (edge H hn hc j.val) ≤ P.N^(7/10:ℝ) := by
  obtain ⟨_,_,t,r,g,p,rfl,f⟩ := r₁
  obtain ⟨z,y⟩ := support_date r f a j keep np weak ht
  exact ⟨⟨hn,hc,_,r,g,p,project_one q t j s,change_one f r.data no z⟩,z.2.1,z.2.2.1,y⟩

end
end CoulombR12.Volume
