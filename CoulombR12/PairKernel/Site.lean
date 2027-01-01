import CoulombR12.PairKernel.Angle

/-! Terminal growth pays every non-hinge contact, including contacts outside the chosen subgraph. -/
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

def Boundary (B : VlasovBackground) (A : Graph.Settings) (μ : ℝ)
    (S : Set (Fin n)) (o : Option (LocalEdge P)) :=
  ∀ e : LocalEdge P, e.left ∈ S ∨ e.right ∈ S → some e ≠ o → Light B A μ e

def Regime (B : VlasovBackground) (A : Graph.Settings) (μ : ℝ)
    (G : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (o : Option (LocalEdge P)) :=
  (∀ j ∈ G.edgeSet, some (labels hn hc j) ≠ o →
    Graph.values B A (labels hn hc) j ≤ (n:ℝ)^μ) ∧
  (∀ g, o = some g → name g ∈ G.edgeSet ∧ μ = μ₁ ∧ Acute g)

theorem boundary (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x)
    (gr : Admission.terminal w F.base A β η k (labels hn hc) G) (em : η ≤ μ)
    (rg : Regime F.base A μ G hn hc o) : Boundary F.base A μ G.verts o := by
  intro e m ne
  have rd : labels hn hc (name e) = e := labels_inverse ..
  unfold Light
  rw [tr.setup.size]
  have eq₀ : mass F.base A e = Graph.values F.base A (labels hn hc) (name e) := by
    unfold Graph.values;rw [rd];rfl
  rw [eq₀]
  by_cases b : name e ∈ G.edgeSet
  · exact rg.1 _ b (by rwa [rd])
  refine (Incidence.physical tr _).trans (le_trans ?_
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega) :
      1 ≤ (n:ℝ)) em))
  by_contra! p
  have g : (⊤ : SimpleGraph (Fin n)).Adj e.left e.right := e.property.2.2
  rcases m with l|r
  · exact gr.2.2 _ (.inl ⟨e.left,l,e.right,g,b,p,rfl⟩)
  rw [name,Sym2.eq_swap] at p b
  exact gr.2.2 _ (.inl ⟨e.right,r,e.left,g.symm,b,p,rfl⟩)

structure Site (w : Coordinates.Range) (U : Calibration B) (A : Graph.Settings)
    (K μ : ℝ) (S : Set (Fin n)) (o : Option (LocalEdge P)) : Prop where
  room : Room w U A K μ P.N
  facts : Facts B w A U P
  tested : Tested B A U P
  edge : Boundary B A μ S o
  apex : ∀ g, o = some g → μ = μ₁ ∧ U.Applies g ∧ Acute g
  number : 3 ≤ n
  common : P.cls = fun _ => 0

include ok h in
theorem isolated_apex (edge : Boundary B A μ S o) (touch : g.left ∈ S ∧ g.right ∈ S)
    (uniq : o = some g) (tested : Tested B A U P) : U.Applies g := by
  apply h.fits _ (tested _ ?_)
  intro f adj
  have m := edge f (Residence.touch_adj touch adj) (by
    rw [uniq];exact mt Option.some.inj adj.1.symm)
  have n₁ : 1 ≤ P.N := by linarith [h.setup.n₃]
  have r : μ ≤ (1-ι₀/2)+ (-(1/3:ℝ))*2 := ok.ms.trans (by norm_num [μ₀,ι₀,Tree.d₀,Fan.η])
  apply le_trans m
  apply le_trans (Real.rpow_le_rpow_of_exponent_le n₁ r)
  rw [Real.rpow_add P.hN,show (2:ℝ) = ((2:ℕ):ℝ) from rfl,Real.rpow_mul_natCast P.hN.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_pos_of_pos P.hN _).le
    (h.lower g.left g.right g.property.2.2 0 h.start) 2) (Real.rpow_pos_of_pos P.hN _).le

end
end CoulombR12.PairKernel
