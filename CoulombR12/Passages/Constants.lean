import CoulombR12.Returns.Chain
import CoulombR3.Section2.PulsePhysical

/-! Local encounters. Constants are selected before the pair and the
prefix. Only the length scale depends on the spatial Lipschitz bound
and the macroscopic observation time. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
variable {T D : ℝ}



structure Bounds where
  D : ℝ
  R : ℝ
  C : ℝ
  dn : 0 ≤ D
  raw : 1 ≤ R
  large : 24 ≤ C
  guard : 4*(R+1)^2 ≤ C

namespace Bounds
variable (B : Bounds)

def G := Real.exp (3+B.D)
def K := 1 + B.C * ((B.C+2) * B.G + 1) + 2*B.C^2*B.G
def F := 2+2*B.C*B.K
def η := (2*B.C*B.G)⁻¹
def H := (B.C+B.F)*B.G
def M := 1+2*B.H
def speedFactor := max 1 (max (Real.sqrt (12*B.H+6)) (Real.sqrt (8*B.R^2/B.η)))
def passage := 2*(7+10*B.D)*B.M/B.η
def c := (1+2*B.passage)⁻¹
def hi := B.M+1
lemma cp : 0 < B.C := by linarith [B.large]
lemma gp : 0 < B.G := Real.exp_pos _
lemma kp : 0 < B.K := by unfold K; positivity [B.cp,B.gp]
lemma fp : 0 < B.F := by unfold F; positivity [B.cp,B.kp]
lemma ep : 0 < B.η := by unfold η; positivity [B.cp,B.gp]
lemma hp : 0 < B.H := by unfold H; positivity [B.cp,B.fp,B.gp]
lemma mp : 0 < B.M := by unfold M; positivity [B.hp]
lemma pp : 0 < B.passage := by unfold passage; positivity [B.dn,B.mp,B.ep]
lemma low : 0 < B.c := by unfold c; positivity [B.pp]
lemma high : 1 ≤ B.hi := by unfold hi; linarith [B.mp]
lemma one : 1 ≤ B.speedFactor := le_max_left ..
lemma le : B.c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [B.pp])

structure Small (ε : ℝ) : Prop where
  quarter : ε ≤ 1/4
  energy : ε*B.F*(2*B.C*B.G) ≤ 1
  square : ε^2 ≤ B.η/2
  virial : 5*ε*B.M + (17/4:ℝ)*ε^2 ≤ B.η/4

theorem small : ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ e → B.Small ε := by
  have p : ∀ᶠ ε : ℝ in 𝓝 0, ε < 1/4 := gt_mem_nhds (by norm_num)
  have h (f : ℝ → ℝ) (hf : Continuous f) (z : f 0 = 0) (a) (ap : 0 < a) :
      ∀ᶠ x in 𝓝 0, f x < a :=
    hf.continuousAt.eventually (gt_mem_nhds (z.trans_lt ap))
  have j := h (fun ε => ε*B.F*(2*B.C*B.G)) (by fun_prop) (by simp) 1 zero_lt_one
  have k := h (fun ε => ε^2) (by fun_prop) (by simp) _ (half_pos B.ep)
  have l := h (fun ε => 5*ε*B.M+(17/4:ℝ)*ε^2) (by fun_prop) (by simp) (B.η/4)
    (by positivity [B.ep])
  have u : ∀ᶠ ε in 𝓝 (0:ℝ), B.Small ε := by
    filter_upwards [p,j,k,l] with ε a b c d
    exact ⟨a.le,b.le,c.le,d.le⟩
  obtain ⟨e,ep,i⟩ := Metric.mem_nhds_iff.mp u
  refine ⟨e/2,half_pos ep,fun ε en el => i ?_⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg en]
  exact el.trans_lt (half_lt_self ep)

end Bounds

def cell (T D : ℝ) := min (T/8) (Local.localTime D/4)
lemma cell_spec (tp : 0 < T) (dn : 0 ≤ D) :
    0 < cell T D ∧ 4*cell T D < T ∧ 4*cell T D ≤ Local.localTime D := by
  unfold cell
  have := Local.localTime_pos dn
  exact ⟨by positivity,by linarith [min_le_left (T/8) (Local.localTime D/4)],
    by linarith [min_le_right (T/8) (Local.localTime D/4)]⟩

end Passages
end
end CoulombR12
