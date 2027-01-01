import CoulombR12.Graph.Stamps
import CoulombR3.Section3.StopContinuous
import CoulombR3.Section3.StopPressure

/-! The same labelled graphs, Kruskal factors, stamp penalties and rank
thresholds as in ATG, using the R12 distinguished set and graph time laws. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {r₀ : Settings} {E : Set ℝ}

open SimpleGraph CoulombR3.Section3 CoulombR3.Section3.FirstEquality Sync
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {Z D₀ : ℝ}
    {f : Sym2 (Fin n) → LocalEdge P} {r : Coordinates.Range}


def flags (B : VlasovBackground) (ψ : ℝ) (f : Sym2 (Fin n) → LocalEdge P) :=
  Finset.univ.filter fun j => ¬j.IsDiag ∧ marked B ψ (f j)

def sums (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (t : ℝ) := fun j => Graph.total B u (f j) t

def stamps (B : VlasovBackground) (u : Settings) (hn : 3 ≤ n)
    (f : Sym2 (Fin n) → LocalEdge P) (t : ℝ) (j : Sym2 (Fin n))
    (i : Fin (blockCount n)) :=
  (law B u (f j) t).real (bin B.T (by exact_mod_cast hn : 3 ≤ (n:ℝ)) i)

def price (B : VlasovBackground) (u : Settings) (D Z : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (t : ℝ) : Pins.Graphs n → ℝ :=
  weightP ((n:ℝ)^u.ζ) D Z (Real.log n) (sums B u f t) (Graph.stamps B u hn f t)

def rank (B : VlasovBackground) (u : Settings) (D Z : ℝ)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (g : ℕ) (t : ℝ) :=
  rankSum (flags B u.ψ f) (price B u D Z hn f t) g

def controlled (r : Coordinates.Range) (B : VlasovBackground) (u : Settings)
    (D Z : ℝ) (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (t : ℝ) :=
  ∀ j ≤ r.R, rank B u D Z hn f j t ≤ boundAt r n j

def cross (r : Coordinates.Range) (B : VlasovBackground) (u : Settings)
    (D Z : ℝ) (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (t : ℝ) :=
  ∃ j ≤ r.R, boundAt r n j ≤ rank B u D Z hn f j t

namespace Setup
variable (H : Setup P)
include H

theorem continuous_rank (hP : IsPhysicalSystem B S w s P) (u : Settings)
    (D Z : ℝ) (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (g : ℕ) :
    ContinuousOn (rank B u D Z hn f g) (Icc 0 P.t₁) := by
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact Stop.rank_cont (flags B u.ψ f) (price B u D Z hn f) g (fun K =>
    Stop.graph_cont (sums B u f) (Graph.stamps B u hn f) _ _ _ _
      (Real.rpow_pos_of_pos a u.ζ) K (fun j => H.continuous_total hP u (f j))
      (fun _ ht j => H.total_pos B u (f j) ht) (fun j _ => H.continuous_law hP u (f j) _))

theorem closed_cross (hP : IsPhysicalSystem B S w s P) (u : Settings)
    (D Z : ℝ) (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (r : Coordinates.Range) :
    ClosedOn (Icc 0 P.t₁) (cross r B u D Z hn f) :=
  ClosedOn.some (K:=Iic r.R) (D:=fun j t => boundAt r n j ≤ rank B u D Z hn f j t)
    (finite_Iic _) (fun _ _ => isClosed_Icc.isClosed_le continuousOn_const
      (H.continuous_rank hP u D Z hn f _))

theorem endpoint (hP : IsPhysicalSystem B S w s P) (pos : 0 < P.t₁)
    (safe : ∀ v ∈ Ico 0 P.t₁, ¬cross r B r₀ D Z hn f v) :
    controlled r B r₀ D Z hn f P.t₁ := by
  intro j hj
  have b := H.continuous_rank hP r₀ D Z hn f j
  have h : Icc 0 P.t₁ ∈ 𝓝[<] P.t₁ := mem_of_superset (Ioo_mem_nhdsLT pos) Ioo_subset_Icc_self
  refine le_of_tendsto ((b _ (right_mem_Icc.mpr pos.le)).mono_of_mem_nhdsWithin h) ?_
  filter_upwards [Ioo_mem_nhdsLT pos] with v hv
  exact (lt_of_not_ge fun e => safe v ⟨hv.1.le,hv.2⟩ ⟨j,hj,e⟩).le

end Setup
end Passages.Graph
end
end CoulombR12
