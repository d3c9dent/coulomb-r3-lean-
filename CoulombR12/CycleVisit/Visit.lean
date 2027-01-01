import CoulombR12.CycleVisit.Stable

/-! Two alternatives for the omitted observation. The short regime never invokes the long-return estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleVisit
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag CycleLocal Returns
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleLong (trueTime)
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v : ℝ} {P : V → PhasePoint}
  {F : FlowData a T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}
  {Z Z' : PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}

variable {l : 2 ≤ D.dist i j}

def seeds (h : Layout D I) (F : FlowData a T) :=
  CycleMotion.initial h F (fun _ => 0)

def reading (h : Layout D I) (F : FlowData a T) (i j : V) (l : 2 ≤ D.dist i j)
    (Y : Config I) (K : Set PhasePoint) (δ J u v : ℝ) :=
  CycleTrim.probe h F (fun _ => 0) i j K
    (CycleRate.window (roundTrip h.tree i j l) i F 6 δ (16*J*u) (J*v)) (16*J*u) (J*v) Y

structure Meet (h : Layout D I) (F : FlowData a T) (i j : V) (l : 2 ≤ D.dist i j)
    (Y : Config I) (K : Set PhasePoint) (s δ J E R p q u v : ℝ) : Prop where
  live : Live h Y i j l a T s δ
  localized : seeds h F Y ∈ CycleTrim.within V K
  dp : 0 < δ
  ds : δ ≤ 1
  ep : 1 ≤ E
  large : widen F E ≤ J
  up : 0 < u
  vp : 0 < v
  qp : 0 < q
  rp : 0 ≤ R
  pscale : p ≤ 2*u
  dr : δ*R ≤ 2*u
  qscale : v ≤ q+R
  full : q+R ≤ 2*v
  short : a ≤ Local.localTime F.toDensity.M/4
  neg : trueTime p q s
  near : coast F s (seeds h F Y i) - coast F s (seeds h F Y j) ∈ box (E*u) (E*v)

namespace Meet
variable (m : Meet h F i j l Y K s δ J E R p q u v)
include m

lemma jp : 1 ≤ J := m.ep.trans ((grow F m.ep).trans m.large)

lemma value (k : t ∈ Icc (-a) T) (e : |t-s| ≤ δ/2) (w : |t-s| * q ≤ u)
    (b : coast F t (seeds h F Y i) - coast F t (seeds h F Y j) ∈ box (16*J*u) (J*v)) :
    reading h F i j l Y K δ J u v t = ENNReal.ofReal (((16*J*u)^3*(J*v))⁻¹) := by
  have sg : CycleRate.short F 6 δ ∨ trueTime (16*J*u) (J*v) t := by
    by_cases g : CycleRate.short F 6 δ
    · exact Or.inl g
    unfold CycleRate.short at g
    exact Or.inr (signed m.neg k m.qp.le m.rp m.pscale m.dr m.qscale w
      (by linarith [m.short,m.dp]) (zero_lt_one.trans_le m.jp))
  have a := m.live.stable k le_rfl m.dp e sg
  unfold coast seeds at b
  unfold reading CycleTrim.probe
  rw [ite_eq_left ⟨a,CycleTrim.all_local _ m.localized⟩,CycleMotion.edge,atom,one_mul,one_mul,indicator_of_mem b]

lemma large_hit :
    reading h F i j l Y K δ J u v s = ENNReal.ofReal (((16*J*u)^3*(J*v))⁻¹) := by
  refine m.value m.live.mem (by simp; linarith [m.dp]) (by simp [m.up.le]) ?_
  have e := (grow F m.ep).trans m.large
  have n := box_mem.mp m.near
  exact box_mem.mpr ⟨n.1.trans (mul_le_mul_of_nonneg_right (by linarith [m.jp]) m.up.le),
    n.2.trans (mul_le_mul_of_nonneg_right e m.vp.le)⟩

lemma small_hit (a : u ≤ δ*R) :
    ∃ t₀, ∀ t ∈ Icc t₀ (t₀+u/(8*v)),
      reading h F i j l Y K δ J u v t = ENNReal.ofReal (((16*J*u)^3*(J*v))⁻¹) := by
  have vp := m.vp
  have up := m.up
  have b : u ≤ δ*(2*v) := a.trans (mul_le_mul_of_nonneg_left (by linarith [m.qp,m.full]) m.dp.le)
  have w : u/(8*v) ≤ δ/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [m.dp])
  obtain ⟨t₀,g⟩ := one_side m.live.mem (show 0 ≤ u/(8*v) by positivity)
    (by linarith [m.live.size,m.dp])
  refine ⟨t₀,fun t l => ?_⟩
  obtain ⟨z,f⟩ := g t l
  have d := (le_div_iff₀ (show 0 < 8*v by positivity)).mp f
  have e : |t-s| * q ≤ u :=
    (mul_le_mul_of_nonneg_left (by linarith [m.rp,m.full] : q ≤ 8*v) (abs_nonneg _)).trans d
  have uv := b.trans (mul_le_of_le_one_left (by positivity) m.ds)
  exact m.value z (f.trans w) e (persist F m.live.mem z m.ep up vp uv m.large m.near f)

end Meet

end
end CoulombR12.CycleVisit
