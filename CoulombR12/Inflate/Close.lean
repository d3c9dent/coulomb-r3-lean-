import CoulombR12.Inflate.Distance
import CoulombR12.ForceTree.Result

/-! The admissible histories force the comparison distance into the Borel speed-shell majorant. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}
open Route
open scoped Interval
variable {V : Type} [Fintype V] [DecidableEq V] {v y z : V} {p : V → RoughPin}
    {b : Frame V a T} {U : Frame.Pulses b C N} {pred : V → V} {S : Finset V}
open CoulombR3.Section3.Orbit Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {σ : V → Fin n} {i₁ j₁ : Fin n}
    {U₀ : Frame.Pulses b C n} {H : ℝ} {F : FlowData a T}

lemma gap_lt {x y : PhasePoint} (h : Marks.speed N x y < 1) :
    Dist.dist x y ≤ Marks.speed N x y := by
  rw [Marks.speed] at h ⊢
  have q := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
  rw [min_eq_right q.le,Prod.dist_eq,dist_eq_norm,dist_eq_norm,Marks.gap]
  exact le_trans (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))) (le_add_of_nonneg_right (by positivity))

lemma initial (h : Graph.enlarged B u e P.t₁) (zp : 0 < u.ζ) (hn₁ : 1 < P.N) :
    Dist.dist (history P 0 e.left) (history P 0 e.right) ≤ e.initialScale := by
  have z : e.initialScale < 1 := (rare h).1.trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hn₁ (show -u.ζ/4 < 0 by linarith))
  exact gap_lt (N:=P.N) (x:=Marks.start P e.left) (y:=Marks.start P e.right) z

lemma reading (h : Graph.enlarged B u (labels hn hc s(i₁,j₁)) P.t₁)
    (zp : 0 < u.ζ) (hn₁ : 1 < P.N) (ne : i₁ ≠ j₁) :
    Dist.dist (history P 0 i₁) (history P 0 j₁) ≤ (labels hn hc s(i₁,j₁)).initialScale := by
  have r := initial h zp hn₁
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i₁,j₁) (by simpa using ne)) with f|f
  · rwa [f.1,f.2] at r
  rwa [f.1,f.2,_root_.dist_comm] at r

include hn hc in
lemma near (s : Graph.Setup P) (date : 0 ≤ P.t₁) (size : P.N = n)
    (t : ForceTree.Result P hn hc U₀ σ p (Comparison.error n) H)
    (h : Graph.enlarged B u (labels hn hc s(σ y,σ (pred y))) P.t₁)
    (zp : 0 < u.ζ) (ne : σ y ≠ σ (pred y)) :
    gap U₀ pred y p ≤ 1*((labels hn hc s(σ y,σ (pred y))).initialScale + tolerance P.N) := by
  have h₁ := reading h zp (by linarith [s.n₃]) ne
  let d := b.change (U₀.forces p)
  have app (v) : Dist.dist (d.initial p v) (history P 0 (σ v)) ≤ tolerance P.N / 4 := by
    have j := t.dyn.dist v 0 ⟨le_rfl,date⟩
    rw [Frame.origin] at j
    rw [size,tolerance]
    norm_num [Comparison.error] at j ⊢
    exact j
  have h₂ := dist_triangle (d.initial p y) (history P 0 (σ y)) (d.initial p (pred y))
  have h₃ := dist_triangle_right (history P 0 (σ y)) (d.initial p (pred y)) (history P 0 (σ (pred y)))
  change Dist.dist (d.initial p y) (d.initial p (pred y)) ≤ _
  linarith only [h₁,h₂,h₃,app y,app (pred y),tol_pos P.hN]

end
end CoulombR12.Inflate
