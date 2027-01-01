import CoulombR12.Centres.Secant

/-! Both histories satisfy the transfer estimate. In particular every crossing edge is regular at the R12 exponent. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {u : LocalEdge P} {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}

def uniformC (D : Calibration B) := max (totalC D) (Mixed.absolute 2 D.c (Mixed.Inputs.size D))

lemma uniformC_one (D : Calibration B) : 1 ≤ uniformC D := by
  refine le_trans ?_ (le_max_right ..)
  unfold Mixed.absolute
  exact le_add_of_nonneg_right (by positivity [D.cp,Mixed.Inputs.size_one D])

def Allow (D : Calibration B) (w : Coordinates.Range) (A : Settings) (ε : ℝ) (n : ℕ) :=
  Mixed.Ready w.p A.A 1 A.ψ D.c (Mixed.Inputs.size D) 2 n ∧
  (n:ℝ)^(2*ε)+(n:ℝ)^(2*ε) ≤ (n:ℝ)^w.p.nu

theorem eventually_allow (D : Calibration B) (p : Scales.Tiny w ε) (fine : Mixed.Fine w.p A.ψ) :
    ∀ᶠ n : ℕ in atTop, Allow D w A ε n := by
  have z := p.2.2.trans_le (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))
  unfold Coordinates.Range.σ LocalTestParams.chi at z
  have i : 2*ε < w.p.nu := by linarith [p.1]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Mixed.ready w.p fine A.ap zero_lt_one D.cp (Mixed.Inputs.size_one D) (by norm_num : (0:ℝ) ≤ 2)),
    tendsto_natCast_atTop_atTop.eventually (Repeat.power i (show (0:ℝ) ≤ 2 by norm_num))]
    with n r m
  exact ⟨r,by rwa [two_mul] at m⟩

structure Side (w : Coordinates.Range) (D : Calibration B) (A : Settings) (Λ : Finset ℝ)
    (d M ε : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  data : Dates.Ready D A w.p Λ d M P
  edge : Insertion.EdgeBounds w B A ε H hn hc
  look : Views B w A P
  full : Complete H (flags B A.ψ (labels hn hc))

theorem side {hc : P.cls = fun _ => 0}
    (p : Scales.Tiny w ε) (tiny : w.p.nu < A.ψ/10^8)
    (b : Insertion.Boundary w A D₀ Z ε n)
    (v : Groups F w cal A Λ D₀ Z n)
    (x : Response.Sample F w cal A Λ β d M ε D₀ Z H hn hc) :
    Side w cal A Λ d M ε H hn hc :=
  ⟨x.data,b x.data x.chosen,v x,Insertion.complete (b x.data x.chosen)
    x.data (Response.epsilon p) tiny⟩

namespace Side
variable {hc : P.cls = fun _ => 0}
    (x : Side w D A Λ d M ε H hn hc)
include x

theorem pay (t : touching29 H e) :
    Marks.weight (labels hn hc e) B.T A.Tbar A.A ≤ P.N^(2*ε)+P.N^(2*ε) := by
  refine (x.data.setup.physical x.data.test _).trans ?_
  have u := x.edge.touching e t
  rw [← x.data.size] at u
  exact u.trans (le_add_of_nonneg_left (Real.rpow_nonneg P.hN.le _))

theorem off (t : touching29 H e) : ¬Marks.marked B A.ψ (labels hn hc e) := by
  obtain ⟨m,i,j,rfl,a,b⟩ := t
  intro z
  exact m (x.full _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using b,z⟩)
    ⟨i,Sym2.mem_mk_left ..,a⟩)
end Side

theorem crossing (x : Side w D A Λ d M ε H T.size T.l.one)
    (y : Side w D A Λ d M ε H T.size T.r.one) (g : Allow D w A ε n)
    (t : touching29 H e) :
    Marks.moment 2 (l T e) (rgt T e) ≤ (n:ℝ)^(-w.σ) := by
  have z := (x.data.prepared.transfer y.data.prepared g.1 g.2).light _ _
    (x.off t) (y.off t) (x.pay t) (y.pay t)
  rw [T.l.size,show -w.p.nu/5000 = -w.σ by unfold Coordinates.Range.σ LocalTestParams.chi; ring] at z
  exact z

end
end CoulombR12.Centres
