import CoulombR12.PairKernel.Site

/-! Two regimes with the actual angle, including the fast edges in the second high range. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords
open TwoChords.Residence (Test Shell equivalent base thin thick reserve shellC)
open TreeVolume (actual)
open CoulombR3.Section4.Marginal (Free)
open Restoration (R Rp)
open VelocityTest (name)
open Residence (same_at)
open Fan (absorb)
variable {n : ℕ} {a M D Z σ η χ μ β s t p q K E Y₀ C H N δ u r V W : ℝ}
    {P : GroupSystem n} {i j l : Fin n} {e f g : LocalEdge P}
    {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {cal : Calibration F.base} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n} {w₀ : Monitor.Targets}
    {X Y : ℝ → PhasePoint} {S : Set (Fin n)} {o : Option (LocalEdge P)}
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Section2.Sync
variable {B : VlasovBackground}
variable {U : Calibration B}
variable (ok : Room w U A K μ P.N) (h : Facts B w A U P)
open VelocityTest Reduction
variable {k : ℕ} {G : Full n}

theorem site (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x)
    (facts : Facts F.base w A cal P) (tested : Tested F.base A cal P)
    (sizes : Room w cal A K μ P.N)
    (gr : Admission.terminal w F.base A β η k (labels hn hc) G) (em : η ≤ μ)
    (rg : Regime F.base A μ G hn hc o) : Site w cal A K μ G.verts o := by
  have b := boundary tr gr em rg
  refine ⟨sizes,facts,tested,b,?_,hn,hc⟩
  intro g m
  obtain ⟨a,u,c⟩ := rg.2 g m
  have r : G.Adj g.left g.right := a
  exact ⟨u,isolated_apex sizes facts b ⟨G.edge_vert r,G.edge_vert r.symm⟩ m tested,c⟩

def Ordinary (B : VlasovBackground) (A : Graph.Settings) (o : Option (LocalEdge P))
    (e : LocalEdge P) :=
  some e ≠ o ∧ ∀ g, o = some g → e.Adj g → FirstRange B A g

namespace Site
variable (y : Site w U A K μ S o)
include y

lemma phase (x : i ∈ S) (ij : i ≠ j) : equivalent P i j := by
  let a := labels y.number y.common s(i,j)
  have t : name a = s(i,j) := Residence.labels_at _ _ ij
  apply Residence.to_pair t
  by_cases m : o = some a
  · exact heavy_phase y.room y.facts (y.apex _ m).2.1 (y.apex _ m).2.2
  have l : a.left ∈ S ∨ a.right ∈ S := by
    rcases same_at t with ⟨v,_⟩|⟨_,v⟩
    · exact .inl (v ▸ x)
    exact .inr (v ▸ x)
  exact light_phase y.room y.facts (y.edge a l (Ne.symm m))

lemma isolate (x : e.left ∈ S ∧ e.right ∈ S) (m : some e ≠ o)
    (z : ∀ g, o = some g → e.Adj g → FirstRange B A g ∨ Fast B w e g) :
    U.Applies e := by
  apply y.facts.fits _ (y.tested _ ?_)
  intro f adj
  have l := y.edge _ (.inl x.1) m
  have n₁ : 1 ≤ P.N := by linarith [y.facts.setup.n₃]
  have sc : P.N^(1/2-ι₀/2-μ) ≤ P.N^(1-ι₀/2)*e.initialScale^2 := by
    rw [show 1/2-ι₀/2-μ = 1-ι₀/2+(-(1/2:ℝ)-μ) by ring,Real.rpow_add P.hN]
    exact mul_le_mul_of_nonneg_left (speed y.room y.facts l) (Real.rpow_pos_of_pos P.hN _).le
  by_cases a : o = some f
  · obtain ⟨v,b,c⟩ := y.apex _ a
    rcases z f a adj with t|t
    · rw [v] at sc
      exact t.trans (y.room.middle.trans sc)
    exact cross y.room y.facts b c t
  refine (y.edge _ (Residence.touch_adj x adj) (Ne.symm a)).trans
    ((Real.rpow_le_rpow_of_exponent_le n₁ ?_).trans sc)
  have v : 2*μ₀ ≤ 1/2-ι₀/2 := by norm_num [μ₀,ι₀,Tree.d₀,Fan.η]
  linarith only [y.room.ms,v]
end Site

end
end CoulombR12.PairKernel
